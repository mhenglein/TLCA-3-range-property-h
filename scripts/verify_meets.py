#!/usr/bin/env python3
"""Check the seven-value counterexample to binary meets and all its dependencies."""
import json
import re
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
from verify import BANNED, COMMIT, REPORT, ROOT, require
from verify_patterns import digest, run


def check():
    record = ROOT / "output/verified.json"
    base = ROOT / "output/TLCA3.lean"
    proofs = [
        ("extension/OrderedRanges.lean", "RangeH"),
        ("extension/Spaced.lean", "extension.OrderedRanges"),
        ("extension/NoLattice.lean", "extension.Spaced"),
        ("checks/Counterexample.lean", "extension.NoLattice"),
        ("extension/MeetShift.lean", "extension.NoLattice"),
        ("extension/MeetExample.lean", "extension.MeetShift"),
        ("extension/NoMeets.lean", "extension.MeetExample"),
        ("extension/MeetBound.lean", "extension.NoLattice"),
        ("checks/Meets.lean", "extension.NoMeets\nimport extension.MeetBound"),
    ]
    specs = [ROOT / "checks" / s for s in
             ("expected.txt", "patterns.txt", "counterexample.txt", "meets.txt")]
    inputs = [base, record, *specs, *(ROOT / p for p, _ in proofs),
              ROOT / "scripts/verify.py", ROOT / "scripts/verify_patterns.py",
              ROOT / "lean-toolchain", Path(__file__).resolve()]
    hashes = {str(p.relative_to(ROOT)): digest(p) for p in inputs}
    prior = json.loads(record.read_text())
    require(prior["status"] == "pass" and prior["commit"] == COMMIT and
            prior["standalone_sha256"] == digest(base), "Rebuild the base proof first")
    for path, sha in prior["sha256"].items():
        require(digest(ROOT / path) == sha, "Changed base input " + path)
    expected = {r[0]: sorted(r[1:]) for f in specs for line in f.read_text().splitlines()
                if (r := line.split())}
    require(len(expected) == 101 and all(set(a) <= {"propext", "Classical.choice", "Quot.sound"}
                                        for a in expected.values()), "Unexpected axiom list")
    source = "section Polonsky\n" + base.read_text() + "\nend Polonsky\n"
    for path, module in proofs:
        body = (ROOT / path).read_text()
        header = "import " + module + "\n"
        require(body.startswith(header), "Unexpected import in " + path)
        source += "\nsection\n" + body.removeprefix(header) + "\nend\n"
    clean = re.sub(r"(?m)--[^\n]*", "", re.sub(r"/-.*?-/", "", source, flags=re.S))
    require(not BANNED.search(clean) and not re.search(r"(?m)^\s*import\s", clean),
            "Unexpected import or proof shortcut")
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work, prefix="meets-") as d:
        cwd = Path(d)
        require(run(cwd, "lean", "--githash").strip() == COMMIT, "Wrong Lean toolchain")
        checker = Path(run(cwd, "lean", "--print-prefix").strip()) / "bin/leanchecker"
        src = cwd / "Meets.lean"
        src.write_text(source)
        out = run(cwd, "lean", "-j2", "-o", "Meets.olean", src.name)
        reports = REPORT.findall(out)
        found = {name: sorted(a.strip() for a in deps.split(",") if a.strip())
                 for name, deps in reports}
        require(len(reports) == len(expected) and found == expected, "Exact axiom mismatch " +
                str([n for n in set(found) | set(expected) if found.get(n) != expected.get(n)]))
        print(len(found), "exact axiom sets matched", flush=True)
        replay = run(cwd, checker, "--verbose", "Meets")
        require("replaying Meets" in replay, "Missing module replay")
        fresh = run(cwd, checker, "--fresh", "--verbose", "Meets")
        require("replaying Meets with --fresh" in fresh, "Missing fresh replay")
        result = {"status": "pass", "lean_commit": COMMIT, "replayed_module": "Meets",
                  "fresh_replay": True, "standalone_sha256": digest(src), "sha256": hashes,
                  "axioms": found}
    for path, sha in hashes.items():
        require(digest(ROOT / path) == sha, "Changed during replay " + path)
    (work / "Meets.lean").write_text(source)
    (ROOT / "output/meets.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Standalone meet counterexample and both replays passed.")


if __name__ == "__main__":
    check()
