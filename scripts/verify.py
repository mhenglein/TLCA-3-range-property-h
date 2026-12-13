#!/usr/bin/env python3
"""Rebuild a source-only copy and replay the resulting declarations."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
LEAN = "4.33.1"
COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
TOOLS = ["lean-toolchain", "lakefile.toml", "lake-manifest.json"]
AXIOMS = {line.split()[0]: sorted(line.split()[1:]) for line in
          (ROOT / "checks/expected.txt").read_text().splitlines() if line.strip()}
REPORT = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")
BANNED = re.compile(r"\b(?:sorry|admit|sorryAx|axiom|constant|native_decide|unsafe|extern|implemented_by|run_tac|run_cmd|set_option\s+debug\.skipKernelTC)\b")


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def run(cwd, *args):
    print("+", *args, flush=True)
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(key, None)
    env["TMPDIR"] = str(cwd)
    proc = subprocess.run(args, cwd=cwd, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode or re.search(r"(?im)^(warning:|error:|.*: (warning|error):)", proc.stdout):
        print(proc.stdout[-6000:], file=sys.stderr)
        raise RuntimeError(f"{args} produced a failure or warning")
    return proc.stdout


def verify():
    require((ROOT / TOOLS[0]).read_text().strip() == "leanprover/lean4:v" + LEAN,
            "Unexpected toolchain pin")
    require(json.loads((ROOT / TOOLS[2]).read_text())["packages"] == [], "Expected no packages")
    files = sorted([ROOT / "RangeH.lean", *(ROOT / "RangeH").rglob("*.lean")])
    modules = {str(f.relative_to(ROOT).with_suffix("")).replace("/", ".") for f in files}
    dependencies = {}
    inputs = {}
    for f in files:
        source = f.read_text()
        clean = re.sub(r"/-.*?-/", "", source, flags=re.S)
        clean = re.sub(r"--[^\n]*", "", clean)
        bad = BANNED.search(clean)
        require(not bad, f"Forbidden token in {f.name}: {bad}")
        name = str(f.relative_to(ROOT).with_suffix("")).replace("/", ".")
        dependencies[name] = set(re.findall(r"(?m)^import\s+([\w.]+)", clean))
    require(all(set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}
                for axioms in AXIOMS.values()), "Unexpected axiom in specification")
    for goal in ("correctTheory", "wadsworth", "polonsky", "exactlyTwo",
                 "problem3", "finiteSpectrum", "identityInfinite"):
        require("RangeH." + goal in AXIOMS, "Missing axiom check for " + goal)
    reach = set()
    queue = ["RangeH"]
    while queue:
        m = queue.pop()
        require(m in dependencies, "Non-project import " + m)
        if m not in reach:
            reach.add(m)
            queue.extend(dependencies[m])
    require(reach == modules, "Unused modules " + str(sorted(modules - reach)))
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work, prefix="replay-") as tmp:
        cwd = Path(tmp)
        for src in [*files, *(ROOT / f for f in TOOLS),
                    ROOT / "checks/Contracts.lean", ROOT / "checks/expected.txt",
                    ROOT / "scripts/verify.py"]:
            key = str(src.relative_to(ROOT))
            target = cwd / key
            target.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(src, target)
            inputs[key] = hashlib.sha256(target.read_bytes()).hexdigest()
        version = run(cwd, "lean", "--version").strip()
        require(f"version {LEAN}," in version and run(cwd, "lean", "--githash").strip() == COMMIT,
                "Wrong Lean version " + version)
        run(cwd, "lake", "build", "RangeH")
        out = cwd / ".lake/build/lib/lean"
        built = {str(p.relative_to(out).with_suffix("")).replace("/", ".")
                 for p in out.rglob("*.olean")}
        require(built == modules, "Unexpected module coverage " + str(built ^ modules))
        run(cwd, "lake", "env", "lean", "checks/Contracts.lean")
        audit = cwd / "checks/Axioms.lean"
        audit.write_text("import RangeH\n" + "".join("#print axioms " + a + "\n" for a in AXIOMS))
        report = run(cwd, "lake", "env", "lean", "checks/Axioms.lean")
        results = {name: sorted(a.strip() for a in deps.split(",") if a.strip())
                   for name, deps in REPORT.findall(report)}
        diff = {n: (AXIOMS.get(n), results.get(n)) for n in set(AXIOMS) | set(results)
                if AXIOMS.get(n) != results.get(n)}
        require(not diff, "Exact axiom comparison failed " + str(diff))
        print(f"{len(results)} exact axiom checks passed", flush=True)
        # Compile a single file with Lean alone, independently of Lake or project imports.
        chunks = ["/- TLCA 3. Polonsky's counterexample reconstructed in Lean 4.33.1.\n"
                  "   Generated by scripts/verify.py. Edit the original modules. -/"]
        visited = set()

        def emit(name):
            if name in visited:
                return
            visited.add(name)
            for child in sorted(dependencies[name]):
                emit(child)
            file = name.replace(".", "/") + ".lean"
            source = (cwd / file).read_text()
            chunks.append("-- " + file + "\n" + re.sub(r"(?m)^import [^\n]*\n", "", source).strip())

        emit("RangeH")
        for file in ("Contracts.lean", "Axioms.lean"):
            chunks.append((cwd / "checks" / file).read_text().removeprefix("import RangeH\n").strip())
        single = cwd / "TLCA3.lean"
        single.write_text("\n\n".join(chunks) + "\n")
        one = run(cwd, "lean", "TLCA3.lean")
        require(REPORT.findall(one) == REPORT.findall(report), "Standalone axiom discrepancy")
        standalone = single.read_bytes()
        output = run(cwd, "lake", "env", "leanchecker", "--verbose", "RangeH")
        seen = set(re.findall(r"(?m)^replaying (RangeH[\w.]*)\s*$", output))
        require(seen == modules, "Replay coverage mismatch " + str(seen ^ modules))
        print(f"{len(seen)} modules replayed", flush=True)
        fresh = run(cwd, "lake", "env", "leanchecker", "--fresh", "--verbose", "RangeH")
        require("replaying RangeH with --fresh" in fresh, "Fresh replay did not run")
        for k, digest in inputs.items():
            require(hashlib.sha256((ROOT / k).read_bytes()).hexdigest() == digest,
                    "Source changed during verification: " + k)
        result = {"status": "pass", "lean": LEAN, "commit": COMMIT, "dependencies": [],
                  "source_only_rebuild": True, "contracts": "pass",
                  "replayed": sorted(seen), "fresh_replay": "RangeH", "axioms": results,
                  "standalone_sha256": hashlib.sha256(standalone).hexdigest(),
                  "sha256": inputs}
    output_dir = ROOT / "output"
    output_dir.mkdir(exist_ok=True)
    (output_dir / "TLCA3.lean").write_bytes(standalone)
    dest = output_dir / "verified.json"
    dest.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Clean build, contracts, exact axioms and fresh replay passed.")


if __name__ == "__main__":
    verify()
