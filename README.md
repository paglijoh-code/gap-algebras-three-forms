# Gap algebras and positive three-forms

Three papers by Johnny Paglino, with complete Lean proofs of the main theorems of the first two, the computer checks for a fourth and a fifth, a Lean proof of most of the main theorem of a sixth, and the computer checks for a seventh. In the third, one theorem has a Lean proof and the two examples have exact computer certificates.

| Paper | Main result | Checks included |
|---|---|---|
| [Graded Lie algebras of maximal class with a gap](papers/chain/main.pdf) | For every q ≥ 2, in characteristic zero, there are exactly three graded Lie algebras with one basis vector in each degree 1, q, q+1, … and [e₁, eᵢ] = eᵢ₊₁ | Complete [Lean 4 proof](lean/README.md) |
| [Unit-shift modules for graded Lie algebras of maximal class with a gap](papers/actions/main.pdf) | All modules over these three algebras with a one-dimensional component in every nonnegative degree and a unit shift | Complete [Lean 4 proof](lean/README.md) of the main theorem and its corollary |
| [Equal Morse counts in distinct components of regular positive three-forms on R⁷](papers/planes/main.pdf) | Two regular positive three-forms with the same number of critical planes of every index that lie in different components | [Exact certificates](papers/planes/ancillary/README.md) for the two examples, [Lean 4 proof](lean/README.md) of Theorem 1.2 only |

The TeX source is next to each PDF.

The folder [papers/derivations/ancillary](papers/derivations/ancillary) has the exact computer checks for a fourth paper, *Nilpotent Lie algebras with the fewest derivations begin in dimension 14*. Run `sh run.sh` there. It needs Python 3.8 or newer and SymPy and takes about a minute. That paper has no Lean proof.

The folder [papers/strengths/ancillary](papers/strengths/ancillary) has the exact computer calculations for a fifth paper, *Recovering a generic positive three-form on R⁷ from its 21 critical heights*. Run `bash run.sh` there. It needs Python 3 with NumPy, SymPy and python-flint and takes less than a minute. That paper has no Lean proof.

The folder [lean/Threshold](lean/Threshold) has a Lean 4 proof for a sixth paper, [*A Sharp Universality Threshold for Graded Three-Step Lie Algebras*](https://hexagonmath.org/abs/2701.00098). It covers the case of three or more outputs and the failure for one output. The failure for two outputs is not proved in Lean, so the main theorem is not fully formalized. See [the description](lean/README.md).

The folder [papers/metabelian/ancillary](papers/metabelian/ancillary) has the exact computer calculations for a seventh paper, [*No nilpotent Lie algebra with abelian derived ideal is rigid among nilpotent Lie algebras in dimension at least seven*](https://hexagonmath.org/abs/2701.01380). Run `bash run.sh` there. It needs Python 3 with NumPy, SymPy and python-flint and takes less than a minute. That paper has no Lean proof.

## How the work was done

The results were found and written with OpenAI Codex and Claude (Anthropic) under the author's direction. The papers have been reviewed only by AI systems, not by an outside mathematician. Corrections are welcome as issues.

## Licence

The code in `lean`, `papers/planes/ancillary`, `papers/derivations/ancillary` and `papers/strengths/ancillary` is under the [MIT licence](LICENSE). The author keeps the copyright in the papers.
