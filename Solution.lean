module

public import LpZonoid

public section

/-!
# Proofs of the statements in `Challenge.lean`

The definitions and the full development are in `LpZonoid`.
-/

open MeasureTheory Set Matrix Module Filter Topology Metric
open scoped ENNReal Pointwise

namespace LpZonoid

theorem zonoid_ineq {κ : Type*} [Fintype κ] {p : ℝ} (hp : 1 ≤ p) {Z : Set (κ → ℝ)}
    (hZ : IsZonoid p Z) :
    volume (firey p Z (-Z)) ≤ 2 ^ Fintype.card κ * volume Z := by
  rcases hp.eq_or_lt with rfl | hp
  · exact (volume_firey_one hZ).le
  · exact volume_firey_neg_le hp hZ

theorem zonoid_eq_iff {κ : Type*} [Fintype κ] {p q : ℝ} (hpq : p.HolderConjugate q)
    {Z : Set (κ → ℝ)} (hZ : IsZonoid p Z) :
    volume (firey p Z (-Z)) = 2 ^ Fintype.card κ * volume Z ↔
      volume Z = 0 ∨ ∃ T : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ), Z = T '' posBall q κ := by
  classical
  exact volume_firey_eq_iff hpq hZ

theorem zonoid_one {κ : Type*} [Fintype κ] {Z : Set (κ → ℝ)} (hZ : IsZonoid 1 Z) :
    volume (firey 1 Z (-Z)) = 2 ^ Fintype.card κ * volume Z := by
  exact volume_firey_one hZ

theorem zonoid_infty_ineq {κ : Type*} [Fintype κ] {K : Set (κ → ℝ)} (hc : IsCompact K)
    (hK : Convex ℝ K) (h0 : (0 : κ → ℝ) ∈ K) :
    volume (convexHull ℝ (K ∪ -K)) ≤ 2 ^ Fintype.card κ * volume K := by
  exact volume_convexHull_neg_le hc hK h0

theorem projection_ineq {m : Type*} [Fintype m] (E : Submodule ℝ (Eu m)) {q : ℝ} (hq : 1 ≤ q) :
    volE E (E.orthogonalProjectionOnto '' lqBall q m) ≤
      2 ^ finrank ℝ E * volE E (E.orthogonalProjectionOnto '' lqBallPos q m) := by
  exact volE_proj_ball_le E hq

theorem projection_eq_iff {m : Type*} [Fintype m] (E : Submodule ℝ (Eu m)) {q : ℝ} (hq : 1 < q) :
    volE E (E.orthogonalProjectionOnto '' lqBall q m) =
        2 ^ finrank ℝ E * volE E (E.orthogonalProjectionOnto '' lqBallPos q m) ↔
      SplitBasis E := by
  exact volE_proj_ball_eq_iff E hq

theorem projection_infty {m : Type*} [Fintype m] (E : Submodule ℝ (Eu m)) :
    volE E (E.orthogonalProjectionOnto '' cube m) =
      2 ^ finrank ℝ E * volE E (E.orthogonalProjectionOnto '' cubePos m) := by
  exact volE_proj_cube E

end LpZonoid
