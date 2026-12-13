#!/usr/bin/env python3
"""Build both papers in a clean directory and package their editable sources."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parent.parent
PAPERS = ("TLCA3", "FinitePatterns")
SOURCES = [f"paper/{stem}.tex" for stem in PAPERS] + ["paper/references.bib"]
EPOCH = "1797120000"  # 13 December 2026, UTC
ARCHIVE = "LaTeX.zip"


def package(path):
    # Fixed entry times and uncompressed files keep the archive reproducible.
    with ZipFile(path, "w") as archive:
        for name in SOURCES + ["scripts/build_papers.py"]:
            archive.writestr(ZipInfo(name), (ROOT / name).read_bytes())
        archive.writestr(ZipInfo("BUILD.txt"), (
            "TLCA 3 verification project\n\n"
            "With Python 3.9 or newer and Tectonic 0.17.0 on PATH, run\n"
            "    python3 scripts/build_papers.py\n"
            "from the extracted directory. The first run may fetch TeX packages.\n"
            "Add --only-cached to use a populated offline cache.\n"
            "Both PDFs and a copy of this archive appear in paper/.\n"
            "The two papers share references.bib. All figures are in the TeX.\n"
            "No Git checkout or Lean installation is needed to build the papers.\n"
        ).encode())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only-cached", action="store_true", help="use the local Tectonic cache")
    args = parser.parse_args()
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=work, prefix="tex-") as name:
        tmp = Path(name)
        env = dict(os.environ, SOURCE_DATE_EPOCH=EPOCH, TMPDIR=str(tmp), RAYON_NUM_THREADS="2")
        for source in SOURCES:
            shutil.copyfile(ROOT / source, tmp / Path(source).name)
        for stem in PAPERS:
            cmd = ["tectonic", "--keep-logs", "--keep-intermediates"]
            if args.only_cached:
                cmd.append("--only-cached")
            subprocess.run(cmd + [stem + ".tex"], cwd=tmp, env=env, check=True, timeout=180)
            for suffix in (".log", ".blg"):
                log = (tmp / (stem + suffix)).read_text(errors="replace")
                defects = ("Overfull", "Missing character:", "undefined references",
                           "undefined citations", "Warning:", "Warning--")
                for line in log.splitlines():
                    if any(d in line for d in defects):
                        raise RuntimeError(stem + " needs review. " + line)
        package(tmp / ARCHIVE)
        for result in [f"{stem}.pdf" for stem in PAPERS] + [ARCHIVE]:
            shutil.copyfile(tmp / result, ROOT / "paper" / result)
            print("Built paper/" + result)


if __name__ == "__main__":
    main()
