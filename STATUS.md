# Partial Lean proof

"PROVED" refers to Lean 4.19.0. Nothing that is only assumed in Lean is called proved.

| Claim of the note | Lean coverage |
|---|---|
| Theorem 1, DWTimesDW1: x = 1+2u, y = 1+4u, a = b = u−u² is normalized and has error coefficient M₁, for every p ≥ 8 | **PROVED in full** by [`Products.first`](lean/Witness.lean). Products.swapFirst and attained also cover interchange. |
| Theorem 1, DWTimesDW3: x = y = 1+2u, a = u−3u², b = u−2u² is normalized and has error coefficient M₃, for every p ≥ 8 | **PROVED in full** by [`Products.third`](lean/Third.lean). |
| Theorem 1: no input exceeds M₁ or M₃ | **PROVED** by Products.maximum after rescaling and by Products.arbitrary on the original signed ticks. The earlier general upper estimates below are larger than M₁ and M₃. |
| Theorem 1: all maximizing inputs | **PROVED** for normalized high words by Products.maximum and Products.attained. Products.arbitrary gives the equivalence for signed inputs in any binades. |
| Theorem 2, ties toward zero or away from zero, limit 11/2 and gap of order √u | **NOT covered**. |
| Theorem 3, identical pairs, strict bound 7/2 and its sharpness | **NOT covered**. |
| Gaps at p = 24 and 53, grids, certificate, stress tests, binary64 runs, prior results | **NOT covered**. |

## Additional upper estimates

[Products.upperBounds](lean/Bounds.lean) proves C ≤ 5/(1+u)² for
DWTimesDW1 and C ≤ (4+u/2)/(1+u)² for DWTimesDW3 at all p ≥ 8.
The unchanged paper’s remark on the absence of machine checking is
superseded for these bounds, the common error accounting, the midpoint
argument in Section 2 and the listed examples. The later Lean files also supersede that remark for localization, the two exact bounds and uniqueness including the independent sign and scale reduction.

For these bounds and the exact results, inputs may be scaled by an additional 2^k
for any k ≥ 0 and results by 2^(2k). The valid predicate and loss
function are unchanged. For Products.maximum the high words in real units lie in [1,2). Products.arbitrary removes these bounds.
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

in ticks of size u⁴. The right column is included in Products.attained, which also verifies normalization and scales both columns by the square of the extra scale. The coefficient of u² is loss·n² divided by the product,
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

## Scope of the later Lean files

[Exact.lean](lean/Exact.lean) uses the Section 1 reduction to positive
high words in [1,2). Products.maximum compares the absolute loss by
cross multiplication with the proposed table fraction for every p ≥ 8
and k ≥ 0. Products.attained verifies every tuple in Optimal, including
the swapped first tuple. The reference numerator and denominator are
positive by Budget.compareRef. Multiplying the loss ratio by N² gives
the coefficient C. Products.eight checks equality for both orders.
Products.scaleLoss covers common grid refinement. [Arbitrary.lean](lean/Arbitrary.lean) proves commutation with independent signed power-of-two factors and carries the comparison back to the original loss and absolute product. Products.arbitrary uses the original valid predicate and nonzero high words. With a zero high word, normalization and exact rounding of the low imply a zero pair. Its equivalence tests exactly the table in the rescaled coordinates. Products.signedExample verifies equality with a negative first operand and different binades.
