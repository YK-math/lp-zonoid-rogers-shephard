module

public import LpZonoid.PIntegral
public import LpZonoid.BodyVolume

@[expose] public section

/-!
# The mean volume of the random polytope and the volume of the `ℓ_q` body
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal

namespace LpZonoid

variable {κ ι J : Type*} [Fintype κ] [Fintype ι] [Fintype J]

/-- The mean volume of the random polytope with radii `r (ρ i)`, where the `r j` are independent
with density `dens p`. -/
noncomputable def meanVol (p : ℝ) (ρ : ι → J) (b : ι → κ → ℝ) : ℝ≥0∞ :=
  ∫⁻ r : J → ℝ, (∏ j, dens p (r j)) * volume (poly (r ∘ ρ) b)

theorem prod_dens_eq_zero {p : ℝ} {r : J → ℝ} (h : ¬ ∀ j, 0 < r j) : ∏ j, dens p (r j) = 0 := by
  push Not at h
  obtain ⟨j, hj⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg (not_lt.2 hj))

theorem wt_prod {p : ℝ} (hp1 : 1 < p) (s : κ → ℝ) :
    ENNReal.ofReal ((p - 1) ^ Fintype.card κ) * ∏ k, ENNReal.ofReal (wt' p (s k)) =
      ENNReal.ofReal (p ^ Fintype.card κ) * ENNReal.ofReal (∏ k, wt p (s k)) := by
  have h0 : ∀ k, 0 ≤ wt' p (s k) := fun k => by
    unfold wt'; split_ifs
    · positivity
    · exact le_rfl
  rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => h0 k,
    ← ENNReal.ofReal_mul (pow_nonneg (by linarith) _), ← ENNReal.ofReal_mul (by positivity),
    ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  unfold wt wt'; split_ifs <;> ring

open Classical in
theorem measurable_facet_term [DecidableEq κ] {p : ℝ} {ρ : ι → J} {b : ι → κ → ℝ} :
    ∀ f : κ → ι, Measurable fun r : J → ℝ => (∏ j, dens p (r j)) *
      (if Facet b (r ∘ ρ) f then
        ENNReal.ofReal (|(rowM b f).det| * ∏ k, ((r ∘ ρ) (f k))⁻¹) else 0) := by
    intro f
    refine (Finset.measurable_prod _ fun j _ =>
      (measurable_dens p).comp (measurable_pi_apply j)).mul (Measurable.ite ?_ ?_ measurable_const)
    · by_cases hf : (rowM b f).det = 0
      · have : {r : J → ℝ | Facet b (r ∘ ρ) f} = ∅ := by
          ext r; simp [Facet, hf]
        rw [this]; exact .empty
      · have : {r : J → ℝ | Facet b (r ∘ ρ) f} =
            ⋂ i, {r | solve b f (r ∘ ρ ∘ f) ⬝ᵥ b i ≤ r (ρ i)} := by
          ext r; simp only [Facet, mem_iInter]
          exact ⟨fun h i => h.2 i, fun h => ⟨hf, h⟩⟩
        rw [this]
        refine .iInter fun i => measurableSet_le ?_ (measurable_pi_apply _)
        have h1 : Continuous fun r : J → ℝ => r ∘ ρ ∘ f := continuous_pi fun k => continuous_apply _
        exact (Continuous.dotProduct ((continuous_solve b f).comp h1) continuous_const).measurable
    · exact (measurable_const.mul (Finset.measurable_prod _ fun k _ =>
        (measurable_pi_apply (ρ (f k))).inv)).ennreal_ofReal

open Classical in
theorem ae_integrand [DecidableEq κ] {p : ℝ} {ρ : ι → J} {b : ι → κ → ℝ} (H : Opp ρ b) :
    ∀ᵐ r : J → ℝ, ((Fintype.card κ).factorial : ℝ≥0∞) *
        ((∏ j, dens p (r j)) * volume (poly (r ∘ ρ) b)) =
      simplexVol κ * ∑ f : κ → ι, (∏ j, dens p (r j)) * (if Facet b (r ∘ ρ) f then
        ENNReal.ofReal (|(rowM b f).det| * ∏ k, ((r ∘ ρ) (f k))⁻¹) else 0) := by
  refine (ae_generic H).mono fun r hr => ?_
  by_cases hpos : ∀ j, 0 < r j
  · have := volume_poly (R := r ∘ ρ) (fun i => hpos (ρ i)) (hr hpos)
    rw [mul_left_comm, this, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs <;> ring
  · simp [prod_dens_eq_zero hpos]

theorem aemeasurable_integrand (p : ℝ) {ρ : ι → J} {b : ι → κ → ℝ} (H : Opp ρ b) :
    AEMeasurable fun r : J → ℝ => (∏ j, dens p (r j)) * volume (poly (r ∘ ρ) b) := by
  classical
  have h1 : Measurable fun r : J → ℝ => ((Fintype.card κ).factorial : ℝ≥0∞)⁻¹ *
      (simplexVol κ * ∑ f : κ → ι, (∏ j, dens p (r j)) * (if Facet b (r ∘ ρ) f then
        ENNReal.ofReal (|(rowM b f).det| * ∏ k, ((r ∘ ρ) (f k))⁻¹) else 0)) :=
    measurable_const.mul (measurable_const.mul
      (Finset.measurable_sum _ fun f _ => measurable_facet_term f))
  refine ⟨_, h1, (ae_integrand (p := p) H).mono fun r hr => ?_⟩
  simp only
  rw [← hr, ← mul_assoc, ENNReal.inv_mul_cancel
    (by exact_mod_cast Nat.factorial_ne_zero _) (ENNReal.natCast_ne_top _), one_mul]

/-- The common identity behind both mean volumes. -/
theorem meanVol_eq {p q : ℝ} (hpq : p.HolderConjugate q) {ρ : ι → J} {b : ι → κ → ℝ}
    (H : Opp ρ b) :
    ENNReal.ofReal ((p - 1) ^ Fintype.card κ) * meanVol p ρ b =
      ENNReal.ofReal (p ^ Fintype.card κ) * simplexVol κ * gam q (Fintype.card κ) *
        volume (lqBody q 1 b) := by
  classical
  have hp1 := hpq.lt
  have hp0 : 0 < p := by linarith
  set n := Fintype.card κ with hn
  have hσ : simplexVol κ ≠ ∞ := by
    have : {c : κ → ℝ | (∀ k, 0 ≤ c k) ∧ ∑ k, c k ≤ 1} = poly (fun _ => 1) (fun k => Pi.single k 1) := by
      ext x
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨x, h1, by simpa using h2, by ext l; simp [Finset.sum_apply, Pi.single_apply]⟩
      · rintro ⟨c, h1, h2, h3⟩
        have : c = x := by rw [← h3]; ext l; simp [Finset.sum_apply, Pi.single_apply]
        exact this ▸ ⟨h1, by simpa using h2⟩
    rw [simplexVol, this]
    exact (isCompact_poly fun _ => one_pos).measure_lt_top.ne
  have hfac : ((n.factorial : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hfac0 : ((n.factorial : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hdot : ∀ i, Measurable fun u : κ → ℝ => u ⬝ᵥ b i := fun i =>
    (Continuous.dotProduct continuous_id continuous_const).measurable
  have hmexp : Measurable fun u => ENNReal.ofReal (Real.exp (-hp p b u)) :=
    (continuous_hp hp1 b).measurable.neg.exp.ennreal_ofReal
  have hwt' : Measurable (wt' p) := Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  -- the contribution of one function
  have hone : ∀ f : κ → ι, ∫⁻ r : J → ℝ, (∏ j, dens p (r j)) * (if Facet b (r ∘ ρ) f then
        ENNReal.ofReal (|(rowM b f).det| * ∏ k, ((r ∘ ρ) (f k))⁻¹) else 0) =
      ENNReal.ofReal ((rowM b f).det ^ 2) *
        ∫⁻ u, (∏ k, ENNReal.ofReal (wt' p (u ⬝ᵥ b (f k)))) *
          ENNReal.ofReal (Real.exp (-hp p b u)) := by
    intro f
    by_cases hf : (rowM b f).det = 0
    · have : ∀ R, ¬ Facet b R f := fun R h => h.1 hf
      simp [this, hf]
    · exact lintegral_facet hp0 H hf
  have hmf := measurable_facet_term (p := p) (ρ := ρ) (b := b)
  have h1 : ((n.factorial : ℕ) : ℝ≥0∞) * meanVol p ρ b =
      simplexVol κ * ∑ f : κ → ι, ENNReal.ofReal ((rowM b f).det ^ 2) *
        ∫⁻ u, (∏ k, ENNReal.ofReal (wt' p (u ⬝ᵥ b (f k)))) *
          ENNReal.ofReal (Real.exp (-hp p b u)) := by
    rw [meanVol, ← lintegral_const_mul' _ _ hfac]
    rw [← Finset.sum_congr rfl fun f _ => hone f, ← lintegral_finsetSum _ fun f _ => hmf f,
      ← lintegral_const_mul' _ _ hσ]
    exact lintegral_congr_ae (ae_integrand H)
  have h2 : ENNReal.ofReal ((p - 1) ^ n) * ∑ f : κ → ι, ENNReal.ofReal ((rowM b f).det ^ 2) *
        ∫⁻ u, (∏ k, ENNReal.ofReal (wt' p (u ⬝ᵥ b (f k)))) *
          ENNReal.ofReal (Real.exp (-hp p b u)) =
      ENNReal.ofReal (p ^ n) * (((n.factorial : ℕ) : ℝ≥0∞) * (gam q n * volume (lqBody q 1 b))) := by
    have hm1 : ∀ f : κ → ι, Measurable fun u : κ → ℝ =>
        (∏ k, ENNReal.ofReal (wt' p (u ⬝ᵥ b (f k)))) * ENNReal.ofReal (Real.exp (-hp p b u)) :=
      fun f => (Finset.measurable_prod _ fun k _ =>
        (hwt'.comp (hdot (f k))).ennreal_ofReal).mul hmexp
    rw [gam_mul_volume hpq b, ← lintegral_const_mul' _ _ hfac,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp only [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [← lintegral_finsetSum _ fun f _ => (hm1 f).const_mul _,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun u => ?_
    have e1 : ((n.factorial : ℕ) : ℝ≥0∞) * ENNReal.ofReal (hess p b u).det =
        ∑ f : κ → ι, ENNReal.ofReal ((rowM b f).det ^ 2) *
          ENNReal.ofReal (∏ k, wt p (u ⬝ᵥ b (f k))) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hess,
        det_sum_vecMulVec, ENNReal.ofReal_sum_of_nonneg fun f _ =>
          mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun k _ => wt_nonneg hp1 _)]
      exact Finset.sum_congr rfl fun f _ => ENNReal.ofReal_mul (sq_nonneg _)
    have e2 : ∀ x y z w : ℝ≥0∞, x * (y * (z * w)) = z * (x * (y * w)) := fun x y z w => by ring
    rw [e2, e1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    have := wt_prod hp1 fun k => u ⬝ᵥ b (f k)
    calc _ = ENNReal.ofReal ((rowM b f).det ^ 2) * ENNReal.ofReal (Real.exp (-hp p b u)) *
          (ENNReal.ofReal ((p - 1) ^ n) * ∏ k, ENNReal.ofReal (wt' p (u ⬝ᵥ b (f k)))) := by ring
      _ = _ := by rw [this]; ring
  refine (ENNReal.mul_right_inj hfac0 hfac).1 ?_
  rw [mul_left_comm, h1, mul_left_comm, h2]; ring

end LpZonoid
