# Publication standard for TLCA 3

These instructions apply to every current and future paper, including companions and appendices. Preserve any stricter research, review and integration requirements. The [publication checklist](PUBLICATION.md) gives the commands for this repository.

## Mathematics and credit

- Preserve the original domain of all closed inputs, equality in ℋ, quantifiers, assumptions, proof dependencies, examples, citations and negative results. Define any order on the classes. Distinguish a bound attained within a range from a term in the ambient calculus.
- Credit Andrew Polonsky for the solution of TLCA Problem 3 and every positive finite size. Separate verification of prior work from the order results, proposals and open questions. Do not claim priority without evidence. Preserve authorship, AI disclosures and the limits of review.
- Lead with the main result and its central idea. Write a mathematical argument that a reader can follow independently of the code. Include definitions, context, proofs, worked examples, related work and limits where relevant. Move implementation details and declaration mappings to a verification section or appendix.
- Keep proof and axiom audits. Check formal statements against the paper. Link the relevant pinned declarations. Record the toolchain, assumptions, exact axiom sets and reproduction commands. Distinguish checked theorems from informal examples. Do not use proof placeholders or hidden assumptions.

## Manuscript style

- Edit the authoritative LaTeX in `paper/`. Use standard single-column `article`, 11 pt on A4, margins near 30 mm, Latin Modern or Computer Modern with matching mathematics, and black type on white. Use a conventional title, existing author credit, date and abstract. Keep normal paragraph indentation and justification, natural pagination, plain page numbers and minimal headers.
- Use numbered sections and subsections, semantic theorem, definition, example and proof environments, aligned mathematical displays, labels and automatic cross-references. Use AMS packages, mathtools, microtype, booktabs, hyperref with unobtrusive links and cleveref as appropriate. Use BibTeX or an equivalent bibliography. Prefer standard commands and math mode to visual approximations.
- Avoid decorative colors, banners, boxes, rules, badges, elaborate headers, forced pages, oversized headings, repeated disclosure text and manually composed page layouts. Use numbered figures and tables where helpful. Do not target a particular page count.

## Review and release

- Coordinate with other writers before editing. Keep changes and build outputs local to this project. Limit parallelism and build papers in sequence. Preserve unmerged work, existing public PDF paths and useful historical links. Retire redundant formats only after preserving unique content.
- Rebuild from clean sources, check the logs, render every page, inspect figures, equations, line breaks and page transitions, and compare the entire paper with the prior text. Resolve missing glyphs, citation and reference defects, overflow and significant warnings. Obtain an independent reading for clarity and fidelity. Investigate findings and rerun affected checks.
- Include all bibliography, figures and local styles in the editable package. Verify an independent build from its extracted contents. Keep PDF, source, download and reproduction links current in the README. Update every reference affected by numbering or pagination.
- For authorized publication, verify the public default branch, commit, matching files, links and repository checks after pushing. Record any remaining concerns. Do not change authorship, submit to a journal or preprint server, contact researchers or publish outside the authorized repository without separate approval.

## Branch hygiene

Branch from current `origin/main` rather than stacking new branches on top of another unmerged worker branch. Keep branches short and flat: integrate small verified increments onto `main` frequently, or keep pushing consecutive steps of a speculative route to the same branch. If more than 5 unmerged worker branches accumulate, integrate and retire ready branches before opening new ones.

After integration into `main`, verify that the worker branch's HEAD is merged
(or its commits are fully incorporated), then delete the remote branch
immediately (`git push origin --delete <branch>`, or let GitHub delete it on PR
merge). When a stacked chain of branches is integrated or superseded by a newer
tip, retire the intermediate branches too so remote branch counts stay small.
Never delete a branch with unmerged commits or an active, unreleased owner
claim unless its contents have been explicitly archived or superseded.
