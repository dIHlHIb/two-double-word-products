# Partial Lean proof

"PROVED" refers to Lean 4.19.0. Nothing that is only assumed in Lean is called proved.

| Claim of the note | Lean coverage |
|---|---|
| Theorem 1, DWTimesDW1: x = 1+2u, y = 1+4u, a = b = u−u² is normalized and has error coefficient M₁, for every p ≥ 8 | **PROVED in full** by [`Products.first`](lean/Witness.lean). The interchanged pair is not a separate statement. |
| Theorem 1, DWTimesDW3: x = y = 1+2u, a = u−3u², b = u−2u² is normalized and has error coefficient M₃, for every p ≥ 8 | **PROVED in full** by [`Products.third`](lean/Third.lean). |
| Theorem 1: no input exceeds M₁ or M₃ | **NOT covered**. The general upper estimates below are larger than M₁ and M₃. |
| Theorem 1: all maximizing inputs | **NOT covered**. |
| Theorem 2, ties toward zero or away from zero, limit 11/2 and gap of order √u | **NOT covered**. |
| Theorem 3, identical pairs, strict bound 7/2 and its sharpness | **NOT covered**. |
| Gaps at p = 24 and 53, grids, certificate, stress tests, binary64 runs, prior results | **NOT covered**. |

## Additional upper estimates

[Products.upperBounds](lean/Bounds.lean) proves C ≤ 5/(1+u)² for
DWTimesDW1 and C ≤ (4+u/2)/(1+u)² for DWTimesDW3 at all p ≥ 8.
The unchanged paper’s remark on the absence of machine checking is
superseded for these bounds, the common error accounting, the midpoint
argument in Section 2 and the listed examples. The subsequent parity
and localization arguments needed to prove the exact maxima remain on paper.

For these bounds only, inputs may be scaled by an additional 2^k
for any k ≥ 0 and results by 2^(2k). The valid predicate and loss
function are unchanged. The high words in real units are assumed to lie in [1,2). The reduction of other inputs to this range by signs and powers of two is a hand argument, not proved in Lean.
See the [Lean guide](lean/README.md).

## Reading the statements

[Products.lean](lean/Products.lean) uses mathematical integers. Write n = 2^p = 1/u (`N p`). Inputs count ticks of size u², so 1 is n², and
1+2u is n²+2n. Products and all later results count ticks of size u⁴. `valid` says that both words are in the format
and RN(x+a) = x. `product` follows the two operation orders: `third = false` is DWTimesDW1 with q = RN(xb), v = RN(ay), j = RN(q+v),
and `third = true` is DWTimesDW3 with r = RN(ab), q = RN(xb+r), j = RN(ay+q). Each fused operation forms the whole integer expression and
rounds once. e = xy − h is the exact residual by definition. `fast` performs all three rounded operations of Fast2Sum.

`loss` is the exact (x+a)(y+b) minus the sum of the two returned words. The theorems state

    first:  loss = 5n² − 8n + 1,     (x+a)(y+b) = (n²+3n−1)(n²+5n−1)
    third:  loss = 4n² − 15n + 6,    (x+a)(y+b) = (n²+3n−3)(n²+3n−2)

in ticks of size u⁴. The right column is plain algebra and is not a separate theorem. The coefficient of u² is loss·n² divided by the product,
which is M₁ and M₃ after division by n⁴. Both losses are positive.

[Binary.lean](lean/Binary.lean) rounds an integer number of ticks. `lg` is the binary logarithm of the magnitude,
`shift` the number of bits beyond p, and the spacing is 2 to that power, or one tick when nothing is discarded.
Floor division gives the two neighbouring multiples, also for negative numbers. The nearer one is taken,
and at a midpoint the tie rule decides. The rule `even` takes the neighbour with even index. A `Word` is a number that
rounding leaves unchanged, so it includes zero. A finer tick by a power of two gives the same rounded value (`rn_scale`).
Exponents are unbounded.

## Checking

`sh check.sh` needs only Lean 4.19.0 and its bundled library. It scans the sources, builds a fresh copy in a
temporary directory, prints the axiom reports and removes its files. The only axioms are `propext`,
`Classical.choice` and `Quot.sound`. No theorem uses `Lean.ofReduceBool` or `native_decide`: finite cases are
evaluated by the kernel. The `#eval` lines are diagnostics and prove nothing. The Lean sources and the shell script are
MIT licensed. This guide is CC BY 4.0.

Author dIHlHIb. Extensive AI assistance. No human expert or journal review.
