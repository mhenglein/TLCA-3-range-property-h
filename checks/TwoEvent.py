"""Replay the two-event supplement with the verified order proof as prefix."""
import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from verify import BANNED, COMMIT, REPORT, ROOT, require
from verify_patterns import digest, run


def check():
    work = ROOT / ".work"
    receipt = ROOT / "output/orders.json"
    base = work / "Orders.lean"
    prior = json.loads(receipt.read_text())
    require(prior["status"] == "pass" and prior["lean_commit"] == COMMIT
            and prior["fresh_replay"] and base.exists()
            and digest(base) == prior["standalone_sha256"],
            "Run python3 scripts/verify_orders.py first")
    files = ["extension/TwoEventBody.lean", "extension/TwoEventDemand.lean",
             "extension/TwoEventMinimum.lean", "extension/TwoEventSpines.lean",
             "extension/TwoEventSwitch.lean", "extension/TwoEventTransfer.lean",
             "extension/TwoEventWords.lean", "extension/TwoEventCycles.lean",
             "extension/TwoEventHistory.lean", "extension/TwoEventOperand.lean", "extension/TwoEventProjection.lean",
             "extension/TwoEventRoute.lean", "extension/TwoEventScreen.lean",
             "extension/TwoEventWaiver.lean", "extension/TwoEventWeight.lean",
             "extension/TwoEventSites.lean", "extension/TwoEventReplay.lean",
             "extension/TwoEventConvex.lean", "extension/TwoEventGrid.lean", "extension/TwoEventWindows.lean",
             "extension/TwoEventEliminate.lean", "extension/TwoEventBalance.lean", "extension/TwoEventColumns.lean",
             "extension/TwoEventClasses.lean", "extension/TwoEventPhase.lean",
             "extension/TwoEventTrack.lean", "extension/TwoEventLeaf.lean", "extension/TwoEventRelay.lean", "extension/TwoEventStream.lean",
             "extension/TwoEventDepth.lean", "extension/TwoEventEscape.lean", "extension/TwoEventInsertion.lean", "extension/TwoEventWidth.lean",
             "extension/TwoEventShallow.lean",
             "extension/TwoEventSigned.lean", "extension/TwoEventFlag.lean", "extension/TwoEventErase.lean", "extension/TwoEventShift.lean",
             "extension/TwoEventAbsorb.lean", "extension/TwoEventValue.lean", "extension/TwoEventColours.lean", "extension/TwoEventOnset.lean", "extension/TwoEventOrder.lean",
             "extension/TwoEventPivot.lean", "extension/TwoEventChoice.lean", "extension/TwoEventBands.lean",
             "extension/TwoEventIndices.lean", "extension/TwoEventWalk.lean", "extension/TwoEventDetour.lean", "extension/TwoEventRatio.lean", "extension/TwoEventClimb.lean", "extension/TwoEventPeak.lean", "extension/TwoEventMonotone.lean", "extension/TwoEventDirect.lean",
             "extension/TwoEventExits.lean", "extension/TwoEventConflict.lean", "extension/TwoEventTags.lean", "extension/TwoEventLinks.lean", "extension/TwoEventIndependent.lean", "extension/TwoEventTally.lean", "extension/TwoEventSupply.lean",
             "extension/TwoEventOpen.lean",
             "extension/TwoEventJoin.lean",
             "checks/TwoEvent.lean"]
    audit = "checks/TwoEvent.txt"
    hashes = dict(prior["sha256"])
    for path in files + [audit, "checks/TwoEvent.py", "output/orders.json"]:
        hashes[path] = digest(ROOT / path)

    def verify_files():
        for path, sha in hashes.items():
            require(digest(ROOT / path) == sha, "Changed input " + path)

    verify_files()
    expected = dict(prior["axioms"])
    for row in (ROOT / audit).read_text().splitlines():
        name, *deps = row.split()
        require(name not in expected and set(deps) <= {"propext", "Quot.sound", "Classical.choice"},
                "Invalid audit entry " + name)
        expected[name] = sorted(deps)
    source = base.read_text()
    modules = {f[:-5].replace("/", ".") for f in prior["sha256"] if f.endswith(".lean")}
    for path in files:
        lines = (ROOT / path).read_text().splitlines(keepends=True)
        while lines and lines[0].startswith("import "):
            dep = lines.pop(0).split()[1]
            require(dep in modules, "Unexpected import " + dep)
        modules.add(path[:-5].replace("/", "."))
        source += "\nsection\n" + "".join(lines) + "\nend\n"
    clean = re.sub(r"(?m)--[^\n]*", "", re.sub(r"/-.*?-/", "", source, flags=re.S))
    require(not BANNED.search(clean) and not re.search(r"(?m)^\s*import\s", clean),
            "Unexpected import or proof shortcut")
    with tempfile.TemporaryDirectory(dir=work, prefix="twoevent-") as folder:
        cwd = Path(folder)
        require(run(cwd, "lean", "--githash").strip() == COMMIT, "Wrong Lean toolchain")
        checker = Path(run(cwd, "lean", "--print-prefix").strip()) / "bin/leanchecker"
        (cwd / "TwoEvent.lean").write_text(source)
        out = run(cwd, "lean", "-j1", "-o", "TwoEvent.olean", "TwoEvent.lean")
        reports = REPORT.findall(out)
        found = {name: sorted(a.strip() for a in deps.split(",") if a.strip())
                 for name, deps in reports}
        require(len(reports) == len(expected) and found == expected,
                "Axiom mismatch " + str([n for n in set(found) | set(expected)
                                         if found.get(n) != expected.get(n)]))
        print(len(found), "exact axiom sets matched", flush=True)
        replay = run(cwd, checker, "--verbose", "TwoEvent")
        require("replaying TwoEvent" in replay, "Missing replay")
        fresh = run(cwd, checker, "--fresh", "--verbose", "TwoEvent")
        require("replaying TwoEvent with --fresh" in fresh, "Missing fresh replay")
    verify_files()
    (work / "TwoEvent.lean").write_text(source)
    print("Both replays passed.", len(hashes), "inputs.")
    print("Standalone SHA-256", hashlib.sha256(source.encode()).hexdigest())


if __name__ == "__main__":
    check()
