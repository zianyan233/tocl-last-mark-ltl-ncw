# The last marked valuation: a doubly exponential lower bound from LTL to nondeterministic co-Büchi automata

[Zenodo archive](https://doi.org/10.5281/zenodo.25835133)

**Independent preprint · 2026-12-30** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[Kupferman–Vardi, §6, final paragraph](https://www.cs.rice.edu/~vardi/papers/lics98rj.pdf#page=19). Negative answer for LTL to nondeterministic co-Büchi word automata whenever possible, and dually universal Büchi. A size 26n+12 formula admits a deterministic co-Büchi monitor yet forces at least 2^(2^n) states in every NCW. This is not an AFMC lower bound or a priority claim. The related tocl-pointed-subset-packing concerns NBW input instead.

[Kupferman–Vardi，§6 末段](https://www.cs.rice.edu/~vardi/papers/lics98rj.pdf#page=19)。对可翻译的 LTL 公式，单指数规模的非确定型共布希自动机并不总是存在；对偶的全称布希问题亦同。大小 26n+12 的公式有确定型共布希监控器，但任意 NCW 至少需 2^(2^n) 个状态。不声称解决 AFMC 问题或取得优先权。相关条目 tocl-pointed-subset-packing 的输入是 NBW。

## Verification

Lean 4.36.0 with prebuilt Mathlib, one module, ten standard-axiom checks. Includes syntax size, word semantics, monitor correctness and cardinality, history intersections, arbitrary NCW lower bound and universal dual. General upper bound by citation, asymptotics and fixed-alphabet extension on paper.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Kupferman and Vardi · ACM TOCL 6(2), 273–294 (2005)](https://doi.org/10.1145/1055686.1055689)
- [Author full version · §6, p. 19, unnumbered final paragraph](https://www.cs.rice.edu/~vardi/papers/lics98rj.pdf#page=19)
- [Precursor · LICS 1998](https://www.cs.rice.edu/~vardi/papers/lics98.pdf)
- [Boker and Kupferman · upper construction, Theorem 3.6](https://faculty.runi.ac.il/udiboker/files/TranslatingToCoBuchi.pdf#page=8)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
