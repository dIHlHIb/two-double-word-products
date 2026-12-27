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
[STATUS](../STATUS.md) for the remaining gap to the exact maxima.

Author dIHlHIb. Heavy AI assistance. No human expert or journal review.
