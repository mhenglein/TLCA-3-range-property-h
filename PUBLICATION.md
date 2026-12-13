# Paper updates

Follow the [permanent publication standard](AGENTS.md) for both papers and future companions. The public reading copies are [the verification](paper/TLCA3.pdf) and [the order paper](paper/FinitePatterns.pdf). Retain both paths.

1. Edit [TLCA3.tex](paper/TLCA3.tex), [FinitePatterns.tex](paper/FinitePatterns.tex) and the [shared bibliography](paper/references.bib) as needed. Both manuscripts draw their own figures. Include any new dependencies in the build script.
2. Check the paper against the formal statements and the prior manuscript. Have an independent reader check mathematical fidelity and readability. Record the findings in [Review.md](Review.md).
3. From a clean checkout run the following commands with Python 3.9 or newer, Lean 4.33.1 and Tectonic 0.17.0.

   ```sh
   python3 scripts/verify_orders.py
   python3 scripts/build_papers.py
   ```

   The paper command builds both PDFs sequentially and writes [LaTeX.zip](paper/LaTeX.zip). The first run may fetch TeX packages. Use `--only-cached` with a populated cache. The source package contains both manuscripts, the bibliography, the same build script and instructions. Unpack it into an empty directory and run the paper command there. Compare each rebuilt PDF byte for byte with the reading copy.
4. Inspect the logs, render every page and resolve layout defects. Check internal citations, links to Lean declarations, section numbers, diagrams and README links. Repeat affected checks after any edits.
5. Review the complete change. Exclude caches, credentials, private files and third-party documents. Publish only authorized changes. Verify the public commit, archive, PDFs, sources, README links and repository checks on the default branch.
