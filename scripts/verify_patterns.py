#!/usr/bin/env python3
"""Replay the standalone TLCA 3 verification together with the finite-pattern extension."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from verify import BANNED, COMMIT, REPORT, ROOT, require


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(cwd, *args):
    env = os.environ.copy()
    env.pop("LEAN_SRC_PATH", None)
    env.pop("LEAN_SYSROOT", None)
    env.update(LEAN_PATH=str(cwd), TMPDIR=str(cwd))
    print("+", Path(args[0]).name, *args[1:], flush=True)
    p = subprocess.run(args, cwd=cwd, env=env, text=True, timeout=1200,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(p.returncode == 0 and not re.search(r"\b(warning|error):", p.stdout),
            "Lean check failed\n" + p.stdout[-4000:])
    return p.stdout


def verify_patterns():
    base = ROOT / "output/TLCA3.lean"
    record = ROOT / "output/verified.json"
    proof = ROOT / "extension/OrderedRanges.lean"
    lists = [ROOT / "checks" / f for f in ("expected.txt", "patterns.txt")]
    inputs = [base, record, proof, *lists, Path(__file__).resolve()]
    hashes = {str(f.relative_to(ROOT)): digest(f) for f in inputs}
    prior = json.loads(record.read_text())
    require(prior["status"] == "pass" and prior["commit"] == COMMIT and
            prior["standalone_sha256"] == digest(base), "Rebuild the base proof first")
    for file, expected in prior["sha256"].items():
        require(digest(ROOT / file) == expected, "Base source changed: " + file)
    expected = {row[0]: sorted(row[1:]) for f in lists for line in f.read_text().splitlines()
                if (row := line.split())}
    require(len(expected) == 58 and all(set(s) <= {"propext", "Classical.choice", "Quot.sound"}
                                       for s in expected.values()), "Unexpected audit list")
    body = proof.read_text()
    require(body.startswith("import RangeH\n"), "Expected the pinned RangeH import")
    source = ("section Polonsky\n" + base.read_text() + "\nend Polonsky\n" +
              body.removeprefix("import RangeH\n"))
    clean = re.sub(r"(?m)--[^\n]*", "", re.sub(r"/-.*?-/", "", source, flags=re.S))
    require(not BANNED.search(clean) and not re.search(r"(?m)^\s*import\s", clean),
            "Unexpected import or proof shortcut")
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work, prefix="patterns-") as d:
        cwd = Path(d)
        require(run(cwd, "lean", "--githash").strip() == COMMIT, "Wrong Lean toolchain")
        checker = Path(run(cwd, "lean", "--print-prefix").strip()) / "bin/leanchecker"
        src = cwd / "OrderedRanges.lean"
        src.write_text(source)
        out = run(cwd, "lean", "-o", "OrderedRanges.olean", src.name)
        found = {name: sorted(a.strip() for a in deps.split(",") if a.strip())
                 for name, deps in REPORT.findall(out)}
        require(found == expected, "Mismatch in exact axioms: " +
                str([a for a in set(found) | set(expected) if found.get(a) != expected.get(a)]))
        print(len(found), "exact axiom sets matched", flush=True)
        replay = run(cwd, checker, "--verbose", "OrderedRanges")
        require("replaying OrderedRanges" in replay, "Missing module replay")
        fresh = run(cwd, checker, "--fresh", "--verbose", "OrderedRanges")
        require("replaying OrderedRanges with --fresh" in fresh, "Missing fresh replay")
        result = {"status": "pass", "lean_commit": COMMIT, "replayed_module": "OrderedRanges",
                  "fresh_replay": True, "standalone_sha256": digest(src), "sha256": hashes,
                  "axioms": found}
    for file, expected_hash in hashes.items():
        require(digest(ROOT / file) == expected_hash, "Changed during replay: " + file)
    (ROOT / "output/patterns.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Standalone finite-pattern proof and both replays passed.")


if __name__ == "__main__":
    verify_patterns()
