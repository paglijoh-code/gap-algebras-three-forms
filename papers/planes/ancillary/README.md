# Reproducing the plane certificates

Run with Python 3.10 or later and assertions enabled. The verifier uses NumPy, SymPy and mpmath. The degree calculation uses only the standard library. From this folder run

```sh
python -B degree.py
python -B verify.py
```

The first script computes the four Euler characteristics before and after removing the hyperplane. Their alternating sum after removal is 21. The second script checks the two ties of Remark 3.1, the two rational planes of Section 5, the symmetry, and Proposition 5.2. It should report 21 simple roots and 13 real planes for each form, with one inversion for `inverted` and zero for `ordered`.

In `inverted.txt` and `ordered.txt` each row starts with three zero-based pivot columns and gives the real and imaginary parts of the twelve remaining entries in units of 10⁻¹⁴. The file `frames.txt` contains integer bases for the positivity test. The input approximations guide a Newton iteration. All acceptance tests use exact arithmetic.

In `verify.py`, `TABLE` lists heights in millionths. The test compares certified intervals of squared heights with exact half-unit rounding boundaries. The eight-place values printed at the end are diagnostic approximations. The equality of the two heights at index 9 for the second form follows from the sign change of a nonzero Plücker ratio under the rotation. This is checked separately from rounding.
