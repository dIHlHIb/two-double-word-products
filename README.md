# Exact worst-case errors for two double-word multiplications

[Read the paper](paper.pdf) · [TeX source](paper.tex) · [Prior examples](controls.csv)

[Joldeş, Muller and Popescu](https://doi.org/10.1145/3121432) gave three product algorithms. [Muller and Rideau](https://doi.org/10.1145/3484514) improved the error bounds and gave close examples. Immediately after Theorem 2.8 (numbering of the [HAL version](https://hal.science/hal-02972245v2), Theorem 2.9 in the journal) they left open the asymptotic optimality of the three bounds. This paper addresses the **first and third** algorithms. The leading upper bounds and much of the rounding analysis are due to them.

The **second** algorithm, DWTimesDW2, is the subject of our earlier repository [sharp-double-word-product](https://github.com/dIHlHIb/sharp-double-word-product). The two works overlap in the model, in the split at xy = 2 taken from Muller and Rideau, in the use of parity on the rounding grids and in the form of the statement. The algorithms, the maxima and the maximizing inputs are different. The other rules for ties and the case of equal operands appear only here. Our repository [rounded-product-error-bounds](https://github.com/dIHlHIb/rounded-product-error-bounds) concerns another operation, one product of two rounded numbers measured in ulps, and shares no result with this one.

## Results

Assume binary precision p ≥ 8 including the leading bit, unbounded exponents and rounding to nearest. A normalized input X consists of two representable numbers x and a satisfying RN(x+a)=x. Likewise Y=y+b. Both inputs must be nonzero. Write u=2^(-p), g=u². We report the absolute relative error of the **exact sum of the two returned words**, divided by g.

Both products compute h=RN(xy), e=xy−h exactly as a residual, w=RN(e+j) and return Fast2Sum(h,w). The order of the operations defining j matters. Each RN in the table specifies one rounding of the whole expression.

| Algorithm in 2017 / 2022 | Steps before w | Exact maximum with ties to even |
|---|---|---|
| 10 / 6, DWTimesDW1 | q=RN(xb), v=RN(ay), j=RN(q+v) | (5−8u+u²) / ((1+3u−u²)(1+5u−u²)) |
| 12 / 8, DWTimesDW3 | r=RN(ab), q=RN(xb+r), j=RN(ay+q) | (4−15u+6u²) / ((1+3u−3u²)(1+3u−2u²)) |

All maximizing inputs are obtained by independently scaling the two pairs below by signed powers of two. Only the first row allows interchange.

| Algorithm | (x, a) | (y, b) |
|---|---|---|
| DWTimesDW1 | (1+2u, u−g) | (1+4u, u−g) |
| DWTimesDW3 | (1+2u, u−3g) | (1+2u, u−2g) |

Two additional results help distinguish the roles of midpoint choices and repeated operands.

* With ties consistently toward zero or consistently away from zero, the first order has limiting worst-case coefficient 11/2. The gap to this value is bounded above and below by positive constants times √u.
* With identical pairs and ties to even the third order always stays below 7/2, and this uniform coefficient cannot be reduced. The examples for these additional results work at **every p ≥ 12**. Neither result determines a finite-precision maximum.

At p=24 the two exact maxima round to 4.9999971390 and 3.9999976754. At p=53 the gaps below 5 and 4 are approximately 5.3291e−15 and 4.3299e−15. The checks compute the gaps as exact fractions first.

## Lean proof of both maxima

Lean 4.19.0 checks that **both maximizing pairs attain the stated fractions**: for every p ≥ 8, with ties to even, the two input pairs in the second table are normalized and give exactly the errors in the first table. So the maxima are at least these values.

For every p ≥ 8 and arbitrarily fine inputs with both high words in [1,2), [Products.upperBounds](lean/Bounds.lean) proves the upper coefficients 5/(1+u)² for the first order and (4+u/2)/(1+u)² for the third, with ties to even. These are the known bounds of Muller and Rideau, not new results. The [Lean guide](lean/README.md) explains the rounding model.

The [exact proof](lean/Exact.lean) also proves the smaller upper coefficients in the table and uniqueness of the normalized maximizing inputs. The [signed result](lean/Arbitrary.lean) proves the bound and characterizes equality on arbitrary input binades. Only the first algorithm permits interchange. The two other tie rules and identical-pair results remain outside these theorems. [STATUS.md](STATUS.md) goes through the claims one by one.

    sh check.sh

builds the [sources](lean) in a temporary directory with Lean 4.19.0 and its bundled library, and prints the axioms used. Set `LEAN`
to the absolute path of the executable if it is not on PATH. The paper predates this addition, so its remark that the proofs are not machine-checked describes the state before it.

## Reproduce

Run from this directory with a POSIX shell, Python 3.9+ and a C compiler such as Clang or GCC supporting signed 128-bit integers, 64-bit long long, binary64 and fma. Keep assertions enabled and use the default rounding mode. No external Python modules, downloads or network access are needed. The run takes well under five minutes on a laptop.

```sh
sh reproduce.sh
```

The script writes three executables and hexadecimal traces in `build/`. It can also run in four sequential stages by passing `grid`, `native`, `exhaust`, then `check`. The last stage expects fresh binaries. To build the paper separately, run pdfLaTeX on `paper.tex`.

| Check | Scope |
|---|---|
| [check.py](check.py) | Rounds arbitrary fractions, verifies the closed forms and traces for p=8…400, and the additional families for p=12…400. Replays six published examples. In controls.csv each component is a numerator divided by two to the indicated power. Printed decimal coefficients are checked to within one unit of the last reported decimal place. |
| [certificate.py](certificate.py) | Given the bounded index ranges and signs from Sections 2 and 3, compares both signed errors by polynomial inequalities on 0 < u ≤ 1/256. It checks 35 and 33 cases and identifies exactly two ordered equalities and one, respectively. This checks the last reduction, with no dependence on the simulations. |
| [grid.c](grid.c) | A separate integer implementation exhausts all normalized pairs with highs in [1,2) and lows on the u³ lattice at p=3,4,5. It also checks that lattice for equal inputs at p=8. For p=8…12 it checks 281,428 ordered pairs per precision with H+K≤12 on a u² lattice, including low magnitudes near 0, u/2 and u. Counts of maximizing ordered pairs on these latter grids must be 2 and 1. |
| [exhaust.c](exhaust.c) | A further integer program, written during the review. It takes all high words in [1,2) and all low words that are zero or of magnitude in [u/4,u]. At p=6 it finds the two closed forms above, with 2 and 1 maximizing pairs. `build/exhaust 7` takes minutes and gives the same result at p=7. A separate program written for the review gave it at p=7 and p=8, there with 4,311,760,896 pairs for each algorithm. p=6 and p=7 lie outside the theorem and smaller nonzero lows are not covered there. |
| [stress.py](stress.py) | Deterministic rational tests cover squares, opposite lows, the transition at xy=2, normalization boundaries and very small lows down to u² times 2^(-1500). |
| [native.c](native.c) | Compares 900 intermediate results with reference traces for 100 binary64 inputs including signed rescalings. Nearest-even uses native operations. The two other rules use exact residuals to adjust midpoint results in software. |

## Related implementations and limits

* [Kairn Mul22.v](https://github.com/danielepanozzo/kairn/blob/main/proofs/theories/Mul22.v) proves a coefficient of 4 with an additive underflow term. [Sqr22.v](https://github.com/danielepanozzo/kairn/blob/main/proofs/theories/Sqr22.v) uses a dedicated algorithm that omits the low square.
* The inspected [NVIDIA CCCL source](https://github.com/NVIDIA/cccl/blob/main/libcudacxx/include/cuda/__fp/fpmp_impl_muladd.h) uses the third order with interchanged operands in `__fpmp2_high_mul`. Its comment reports measured values of 4.0 for general inputs and 3.5 for squares, from the search described in [pull request 12519](https://github.com/NVIDIA/cccl/pull/12519). No GPU execution is needed or claimed.
* The proof assumes the operation order stated above. Underflow, overflow, extra contractions, arbitrary overlapping words and whole library functions lie outside the claims. The finite grids omit sufficiently small lows. The paper handles them analytically.
* [Hubrecht and Melquiond, ARITH 2026](https://www.arith2026.org/program.html), prove by machine at p=53 the bound 5u² for the second algorithm and 3u² for a dedicated square that omits a². That square differs from DWTimesDW3 with equal operands.
* [Jeannerod, Joldeş, Louvet and Muller, ARITH 2026](https://doi.org/10.1109/ARITH69512.2026.00012), give asymptotically optimal bounds for kernels computing ab+c under conditions such as |c| ≥ 2|ab|. These conditions exclude the plain products treated here.
* At p=53 the exact maxima differ from 5 and 4 by less than 10⁻¹⁴. Theorem 1 therefore has no practical effect on error budgets at that precision.
* The proofs are on paper. Lean checks attainment, general upper estimates and both exact maxima with their equality cases. The search for earlier work used public web sources and does not guarantee priority. Please open an issue if you know an earlier proof.

## Authorship and review

GitHub user dIHlHIb. AI systems were used extensively for the proofs, programs and text. An independent AI review re-derived the proofs and tested the statements with its own exact programs. Another AI review compared the Lean statements with the paper, rebuilt the Lean proof and tested changed statements. An independent AI reader compared the added Lean statements with the text. No human expert or journal has reviewed this work.

[License](LICENSE) covers the code and tests under MIT and the text under CC BY 4.0.
