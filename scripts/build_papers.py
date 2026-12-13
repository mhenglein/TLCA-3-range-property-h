#!/usr/bin/env python3
"""Build the two self-contained papers sequentially in a fresh directory."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent.parent
PAPERS = ("TLCA3", "FinitePatterns")
EPOCH = "1797120000"  # 13 December 2026, UTC


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only-cached", action="store_true", help="use the local Tectonic cache")
    args = parser.parse_args()
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=work, prefix="tex-") as name:
        tmp = Path(name)
        env = dict(os.environ, SOURCE_DATE_EPOCH=EPOCH, TMPDIR=str(tmp))
        for stem in PAPERS:
            tex = stem + ".tex"
            shutil.copyfile(ROOT / "paper" / tex, tmp / tex)
            cmd = ["tectonic", "--keep-logs"]
            if args.only_cached:
                cmd.append("--only-cached")
            subprocess.run(cmd + [tex], cwd=tmp, env=env, check=True, timeout=180)
            log = (tmp / (stem + ".log")).read_text(errors="replace")
            defects = ("Overfull", "Missing character:", "undefined references",
                       "undefined citations", "LaTeX Warning:", "Package hyperref Warning:")
            for line in log.splitlines():
                if any(d in line for d in defects):
                    raise RuntimeError(stem + " needs review. " + line)
        for stem in PAPERS:
            pdf = stem + ".pdf"
            shutil.copyfile(tmp / pdf, ROOT / "paper" / pdf)
            print("Built paper/" + pdf)


if __name__ == "__main__":
    main()
