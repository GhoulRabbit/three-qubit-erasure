# Supplementary checks

Use Python 3.10 or later with assertions enabled. The translations script also needs NumPy. Run from this directory.

```sh
python -B translations.py
python -B projections.py
python -B hamming.py
```

* [Translations](translations.py) tests complex inputs by explicit normalized partial traces, including rank-deficient and nonnormal matrices. It also runs 189 rational checks for real scalar multiples of subcube projections translated by the identity on 24 to 120 sites. [Sample run](translations.json).
* [Projections](projections.py) computes integer-scaled maxima for every nonempty subset on one to four bits, with all 118 Hamming tie choices across these dimensions. It checks the rank adjustment bound in both directions. Comparisons against the analytic rate use floating point. [Sample run](projections.json).
* [Hamming balls](hamming.py) checks direct enumeration against the conditional-binomial expression for 36 thresholds and computes the fourth-order rate difference with rational arithmetic. Its final four examples use floating point with truncated binomial tails. They illustrate finite-size effects in the ratio to the leading estimate. [Sample run](hamming.json).

Floating-point residuals may vary by platform. These diagnostics are separate from the [proof certificate](../grams.json) and the [formal checks](../lean/README.md). The asymptotic assertions are proved in the manuscript.
