# A Rogers–Shephard inequality for asymmetric L_p-zonoids

A Lean 4 formalization of the inequality `|Z ⊕_p (-Z)| ≤ 2^n |Z|` for asymmetric `L_p`-zonoids, of the
corresponding inequality for projections of `ℓ_q` balls, and of the equality cases for `1 < p, q < ∞`.

## Result

For compact convex sets `K, L` in `n`-dimensional space containing the origin, the *Firey sum* `K ⊕_p L`
is the convex body with support function `(h_K^p + h_L^p)^(1/p)`. An *asymmetric L_p-zonotope* is a
Firey sum of finitely many segments containing the origin, and an *asymmetric L_p-zonoid* is a Hausdorff
limit of asymmetric `L_p`-zonotopes. Let `1/p + 1/q = 1`.

- `LpZonoid.zonoid_ineq`: `|Z ⊕_p (-Z)| ≤ 2^n |Z|` for every asymmetric `L_p`-zonoid `Z`, `1 ≤ p < ∞`.
- `LpZonoid.zonoid_eq_iff`: for `1 < p < ∞` equality holds if and only if `Z` has volume zero or `Z` is
  the image of `{x ≥ 0 : ∑ x_i^q ≤ 1}` under an invertible linear map.
- `LpZonoid.zonoid_one`: for `p = 1` equality always holds.
- `LpZonoid.zonoid_infty_ineq`: `|conv(K ∪ -K)| ≤ 2^n |K|` for every compact convex set `K` containing
  the origin. This is the case `p = ∞`, a classical inequality of Rogers and Shephard.
- `LpZonoid.projection_ineq`: the orthogonal projection of the unit ball of `ℓ_q^m` to an
  `n`-dimensional subspace `E` has at most `2^n` times the volume of the projection of its part in the
  nonnegative orthant, `1 ≤ q < ∞`.
- `LpZonoid.projection_eq_iff`: for `1 < q < ∞` equality holds if and only if `E` is spanned by `n` unit
  vectors with nonnegative coordinates and pairwise disjoint supports.
- `LpZonoid.projection_infty`: for `q = ∞` equality always holds.

Not formalized: the equality cases of the classical inequality (`p = ∞`, and projections for `q = 1`),
which characterize simplices with a vertex at the origin, and the consequence for intrinsic volumes.

## Method

For finitely many generating vectors `a_i`, let `P` be the convex hull of the origin and the points
`a_i / R_i`, where the `R_i` are independent with `Prob(R_i > r) = exp(-r^p)`. The volumes of `Z` and of
`Z ⊕_p (-Z)` are, up to the same constant, the expected volumes of `P` and of `conv(P ∪ -P)`. The
inequality follows from the classical one applied to each sample. The general case follows by
approximation. For the equality cases of a limit, the directions in which mass persists along an
ultrafilter are considered: either they span a proper subspace, or they form a basis, or the deficit in
the inequality is bounded below along the sequence.

## Relation to earlier work

- The two inequalities are Conjectures 1 and 2 of M. Fradelizi, A. Manui, M. Meyer and C. S. Ndiaye,
  *L_p-Rogers–Shephard type inequalities for L_p-zonoids and symmetric bodies*,
  [arXiv:2607.03582v1](https://arxiv.org/abs/2607.03582v1). They proved the equivalence of the two
  inequalities, the case `p = 2`, and further special cases. For `q = 1` the equality condition proposed
  there for projections is sufficient but not necessary; this remark is not formalized.
- The classical inequality is due to C. A. Rogers and G. C. Shephard, *Convex bodies associated with a
  given convex body*, J. London Math. Soc. 33 (1958) 270–281. It is proved again here.
- K. Kitamura, [lp-rogers-shephard-conjectures-lean](https://github.com/KitaKen1/lp-rogers-shephard-conjectures-lean),
  concerns the conjectures of the same paper for bodies with a centre of symmetry, which are different
  statements. Nothing from it is used.

A limited search in December 2026 found no earlier proof of the two inequalities for general `p`.
Priority is not claimed.

## Files

- `Challenge.lean`: the definitions and statements, for reading.
- `Solution.lean`: the same statements, proved from the development.
- `LpZonoid/`: the full development, using only Mathlib. `LpZonoid/Statement.lean` repeats the
  definitions of `Challenge.lean`.
- `comparator.json`, `formalization.yaml`: verification settings and metadata.

The space is `κ → ℝ` for a finite type `κ`, with the dot product and Lebesgue measure. Volumes on a
subspace are normalized by an orthonormal basis. The proofs use only the axioms `propext`,
`Quot.sound`, and `Classical.choice`.

## How this was produced

Author and maintainer: Yoshitsugu Kojima
([ORCID 0009-0001-7629-4055](https://orcid.org/0009-0001-7629-4055)).

The mathematical argument and an informal note were generated with the AI system Astra 6.3. Claude
Opus 5.6 (Anthropic) checked them, wrote the Lean code, including a different argument for the
equality cases of limits, and prepared this repository. No human expert has reviewed the work, and it
has not been peer reviewed.

## Licence

Apache-2.0. See `LICENSE`.
