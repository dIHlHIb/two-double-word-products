# Checking the two orders

Run `sh check.sh` from the package root with Lean 4.19.0 on PATH
or give its absolute path in `LEAN`. Only bundled modules are required.

The original Binary, Products, Witness and Third modules give the operations
and lower examples. The new proof is for the same `Products.loss`.
[Model](Model.lean) proves that the grid implementation agrees at all integer
arguments with the binade implementation in Radix, including ties of either
sign. Radix, Fast, Scale and the input lemmas are adapted from the
DWTimesDW2 proof by dIHlHIb. Both input words count ticks of size
1/R, where N = 2^p and R = N²·2^k. The output tick is 1/R².
The extra scale index k is arbitrary.

[Accounting](Accounting.lean) treats the contributions before rounding j.
[Costs](Costs.lean) uses the midpoint parity when a sum of integral cross
terms is inexact. It proves bounds on absolute error for the three regions.
[Bounds](Bounds.lean) compares the exact product in each region and
applies the result at p = 8 to both lower examples. The two upper
coefficients are 5/(1+u)² and (4+u/2)/(1+u)². See
[STATUS](../STATUS.md) for the relation of those estimates to the exact maxima.

Author dIHlHIb. Heavy AI assistance. No human expert or journal review.

## Exact bounds

The exact proof starts with normalized inputs. Price proves
the comparison with the two linear lower estimates and localizes an
input that could attain or exceed the table. Trace gives the exact signed
accounting inside the absolute value. FirstMax and Unique prove both
crosses must round down in magnitude, exclude negative lows and force the
two high offsets and low deficits. Fused and Directions handle the residual,
the perturbation by the rounded low product, both grid directions and the
forbidden normalization tie. Exact states maximum and attained in the
original Products model. T = 2^k, G = NT and R = NG. The two sides use
refE and refP in output ticks. The p = 8 examples include both orderings
of the first pair.

[Arbitrary](Arbitrary.lean) removes the binade and sign restrictions. Each input pair may use its own power-of-two tick. If the high magnitudes have integer binary exponents i and j, multiply the pairs by their respective signs and by 2^(2p+j) and 2^(2p+i). Both high words then lie in [R,2R) at k = i+j. Products.rescale proves the exact loss scaling. Products.arbitrary cancels the positive factors from both sides and uses the original absolute product. Pattern tests the signed table up to these rescalings. The worked example uses p = 8, a negative high of −132096 and a positive high of 66560.

Thresholds, Local and Stage contain an alternative version of the localization
steps. The exact proof does not use them; it uses Price and Trace. The script
checks them too. They are in the namespace Budget.Earlier to avoid name collisions.
