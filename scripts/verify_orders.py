#!/usr/bin/env python3
"""Replay the marked construction, finite orders, meet spectrum and comparison criteria."""
import hashlib
import json
import re
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
from verify import BANNED, COMMIT, REPORT, ROOT, require
from verify_patterns import digest, run


def check():
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    base = ROOT / "output/TLCA3.lean"
    old = ROOT / "output/meets.json"
    prior = json.loads(old.read_text())
    require(prior["status"] == "pass" and prior["lean_commit"] == COMMIT and
            prior["fresh_replay"], "Check the earlier proof first")
    for f in [prior, json.loads((ROOT / "output/verified.json").read_text())]:
        for name, sha in f["sha256"].items():
            require(digest(ROOT / name) == sha, "Changed prior input " + name)
    specs = [ROOT / "checks" / name for name in
             ("expected.txt", "patterns.txt", "counterexample.txt", "meets.txt", "orders.txt",
              "comparison.txt")]
    rows = [line.split() for f in specs for line in f.read_text().splitlines() if line.strip()]
    expected = {r[0]: sorted(r[1:]) for r in rows}
    require(len(rows) == len(expected) == 1747 and
            all(set(a) <= {"propext", "Classical.choice", "Quot.sound"} for a in expected.values()),
            "Unexpected list of axiom sets")
    earlier = ["extension/OrderedRanges", "extension/Spaced", "extension/NoLattice",
               "checks/Counterexample", "extension/MeetShift", "extension/MeetExample",
               "extension/NoMeets", "extension/MeetBound", "checks/Meets"]
    added = ["extension/" + name for name in
             ("MarkStep", "MarkArity", "MarkCapture", "MarkCode", "MarkDriver", "MarkOrder",
              "MarkFamily", "FiniteOrders", "Five")] + ["checks/Five"]
    comparison = ["extension/Comparison", "extension/FixedInputs", "extension/Obstruction",
                  "extension/Preorders", "extension/HeadClocks", "extension/Antichain",
                  "extension/FrontierSize", "extension/BinaryTree", "extension/MeetShape",
                  "extension/TiedMeets", "extension/Rate", "extension/Rounds",
                  "extension/ParallelPeak", "extension/Pruning", "extension/Transport",
                  "extension/CopyGap", "extension/Factor", "extension/Protection",
                  "extension/Boundary", "extension/Mixed", "extension/CopyRate",
                  "extension/Support", "extension/Paired", "extension/Plans",
                  "extension/CopySupport", "extension/SupportHeight", "extension/Demand",
                  "extension/Register", "extension/OneRedex", "extension/TwoProbes",
                  "extension/Rank", "extension/RankPath", "extension/RootEvent",
                  "extension/EventProjection", "extension/EventOrder",
                  "extension/EventAlignment", "extension/ClockDescent", "extension/OneTurn",
                  "extension/RedexColour", "extension/RedexPath", "extension/RedexOrigin",
                  "extension/RedexLadder", "extension/CompleteRuns", "extension/WeakSteps",
                  "extension/RunLoss", "extension/Captured", "extension/Recurring",
                  "extension/RedexTest", "extension/BinderTest", "extension/TestStep",
                  "extension/PrefixTest", "extension/HeadTest", "extension/HeadChain",
                  "extension/HeadBlock", "extension/ZeroLoss", "extension/HeadFeed",
                  "extension/Creation", "extension/Single", "extension/Selected",
                  "extension/NormalTest", "extension/Restricted", "extension/Slide",
                  "extension/Depth", "extension/FreeRoot", "extension/Idle",
                  "extension/Frames", "extension/Offers", "extension/GuardedCopies",
                  "extension/Cofinal", "extension/Positions", "extension/Shifts",
                  "extension/Drift", "extension/AlternatingRuns", "extension/ComparableRuns",
                  "extension/IdentityRuns", "extension/ForkRuns", "extension/NestedRuns",
                  "extension/RunExamples",
                  "extension/OpenCalls", "extension/RootCrossing", "extension/FirstCrossing",
                  "extension/CallDecrease", "extension/ExposedBodies", "extension/CallInstances",
                  "extension/EtaObservation", "extension/WrappedTerms", "extension/DecodeBeta",
                  "extension/TwoContractions", "extension/PositiveWrappers",
                  "extension/WrappedComparison", "extension/WrappedPass",
                  "extension/GrowthAgreement", "extension/WrappedStages",
                  "extension/CopyUp", "extension/IdentitySteps", "extension/BypassAgreement",
                  "extension/ProjectRuns", "extension/FinalRuns", "extension/Thunks",
                  "extension/ThunkHead", "extension/ThunkOrder", "extension/ThunkSteps",
                  "extension/ThunkTrim", "extension/ThunkComparison", "extension/MarkerSites",
                  "extension/Offset", "extension/MarkerCriterion", "extension/OffsetExample",
                  "extension/ErasingMoves", "extension/OperatorWork", "extension/RankSpread",
                  "extension/CentredShift", "extension/InnerChain", "extension/ActiveCalls",
                  "extension/ActiveCriterion", "extension/UnusedTowers", "extension/GrowingCalls",
                  "extension/GrowingSelection", "extension/GrowingLimit",
                  "extension/CallDemand", "extension/Focused", "extension/NestedDemand",
                  "extension/DemandPaths", "extension/DiscardDemand", "extension/LastDemand",
                  "extension/DemandChildren", "extension/DemandRows", "extension/ReturnHole",
                  "extension/BareReturn", "extension/ForwardArgument", "extension/OperatorInterval",
                  "extension/ShiftArgument", "extension/ForwardEdge", "extension/DemandCalls",
                  "extension/DemandCriterion",
                  "extension/GrowingDemand", "extension/DemandExamples", "extension/EtaRows",
                  "extension/MaskedRows", "extension/EtaRowsLimit",
                  "extension/ForwardCriterion", "extension/EtaPieces", "extension/EtaForward",
                  "extension/ForwardTransfer", "extension/SharedArgument",
                  "extension/RunWindow", "extension/SentArgument", "extension/ArgumentRoute",
                  "extension/VariableDescent", "extension/DelayedCut", "extension/LaterShift",
                  "extension/BodyRoute", "extension/BodyArms", "extension/BodyCut",
                  "extension/SentEdge", "extension/SentSelection", "extension/SentCriterion",
                  "extension/SentTransfer", "extension/PaddedRows", "extension/PaddedMasks",
                  "extension/PaddedSelection", "extension/PaddedPieces", "extension/PaddedBound",
                  "extension/PaddedTest",
                  "extension/Veil", "extension/VeiledArgument", "extension/VeiledChart",
                  "extension/VeiledBody", "extension/ExposedBody", "extension/VeiledArms",
                  "extension/VeiledChildren", "extension/QuietShadow", "extension/VeiledCut",
                  "extension/VeiledCommon", "extension/VeiledDelayed", "extension/VeiledEdge",
                  "extension/VeiledRows", "extension/VeiledSelection", "extension/PureCriterion",
                  "extension/PureBounds", "extension/PurePadded", "extension/RepackedRows",
                  "extension/RepackedMasks", "extension/RepackedNormal",
                  "extension/RepackedSelection", "extension/RecurrentSeed",
                  "extension/RecurrentLimit", "extension/CallIntervals", "extension/LongColumn",
                  "extension/RepackedInput", "extension/RepackedPure", "extension/RepackedBridge",
                  "extension/RepackedRepeat", "extension/FixedOperator", "extension/AdjacentNormal",
                  "extension/AdjacentGap", "extension/DoubleInput", "extension/DoubleRows",
                  "checks/Comparison"]
    files = [ROOT / (n + ".lean") for n in earlier + added + comparison]
    inputs = [base, old, *specs, *files, ROOT / "scripts/verify.py",
              ROOT / "scripts/verify_patterns.py", ROOT / "lean-toolchain", Path(__file__).resolve()]
    hashes = {str(p.relative_to(ROOT)): digest(p) for p in inputs}
    source = "section Polonsky\n" + base.read_text() + "\nend Polonsky\n"
    included = {"RangeH"}
    for i, path in enumerate(files):
        if i == len(earlier):
            require(hashlib.sha256(source.encode()).hexdigest() == prior["standalone_sha256"],
                    "Earlier standalone source mismatch")
        if i == len(earlier) + len(added):
            # The order construction at 76bd3fa is unchanged.
            require(hashlib.sha256(source.encode()).hexdigest() ==
                    "04fbb0dccb39e2539fcad5d5868ec37807a81de32eaa839a471592d61e22f323",
                    "Finite-order standalone source mismatch")
        lines = path.read_text().splitlines(keepends=True)
        while lines and lines[0].startswith("import "):
            dep = lines.pop(0).removeprefix("import ").strip()
            require(dep in included, "Unexpected dependency " + dep)
        included.add(".".join(path.relative_to(ROOT).with_suffix("").parts))
        source += "\nsection\n" + "".join(lines) + "\nend\n"
    clean = re.sub(r"(?m)--[^\n]*", "", re.sub(r"/-.*?-/", "", source, flags=re.S))
    require(not BANNED.search(clean) and not re.search(r"(?m)^\s*import\s", clean),
            "Unexpected import or proof shortcut")
    with tempfile.TemporaryDirectory(dir=work, prefix="orders-") as d:
        cwd = Path(d)
        require(run(cwd, "lean", "--githash").strip() == COMMIT, "Wrong Lean toolchain")
        checker = Path(run(cwd, "lean", "--print-prefix").strip()) / "bin/leanchecker"
        src = cwd / "Orders.lean"
        src.write_text(source)
        out = run(cwd, "lean", "-j1", "-o", "Orders.olean", src.name)
        reports = REPORT.findall(out)
        found = {name: sorted(a.strip() for a in deps.split(",") if a.strip())
                 for name, deps in reports}
        require(len(reports) == len(expected) and found == expected, "Axiom mismatch " +
                str([n for n in set(found) | set(expected) if found.get(n) != expected.get(n)]))
        print(len(found), "exact axiom sets matched", flush=True)
        replay = run(cwd, checker, "--verbose", "Orders")
        require("replaying Orders" in replay, "Missing module replay")
        fresh = run(cwd, checker, "--fresh", "--verbose", "Orders")
        require("replaying Orders with --fresh" in fresh, "Missing fresh replay")
        result = {"status": "pass", "lean_commit": COMMIT, "replayed_module": "Orders",
                  "fresh_replay": True, "standalone_sha256": digest(src), "sha256": hashes,
                  "axioms": found}
    for name, sha in hashes.items():
        require(digest(ROOT / name) == sha, "Changed during replay " + name)
    (work / "Orders.lean").write_text(source)
    (ROOT / "output/orders.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Standalone proof and both replays passed.")


if __name__ == "__main__":
    check()
