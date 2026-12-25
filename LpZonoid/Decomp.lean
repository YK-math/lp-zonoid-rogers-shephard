module

public import LpZonoid.Facets

@[expose] public section

/-!
# The volume of the random polytope as a sum over facets
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal

namespace LpZonoid

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

theorem isCompact_poly {b : ι → κ → ℝ} {R : ι → ℝ} (hR : ∀ i, 0 < R i) :
    IsCompact (poly R b) := by
  have h1 : IsCompact {c : ι → ℝ | (∀ i, 0 ≤ c i) ∧ ∑ i, c i * R i ≤ 1} := by
    refine (isCompact_univ_pi fun i => isCompact_Icc (a := (0 : ℝ)) (b := (R i)⁻¹)).of_isClosed_subset
      ?_ ?_
    · rw [setOf_and]
      refine IsClosed.inter ?_ (isClosed_le
        (f := fun c : ι → ℝ => ∑ i, c i * R i) (g := fun _ => 1) (by fun_prop) continuous_const)
      simp only [setOf_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · rintro c ⟨hc, hs⟩ i -
      refine ⟨hc i, ?_⟩
      rw [← one_div, le_div_iff₀ (hR i)]
      exact (Finset.single_le_sum (f := fun i => c i * R i)
        (fun j _ => mul_nonneg (hc j) (hR j).le) (Finset.mem_univ i)).trans hs
  have h2 := h1.image (f := fun c : ι → ℝ => ∑ i, c i • b i) (by fun_prop)
  convert h2 using 1
  ext x
  constructor
  · rintro ⟨c, a1, a2, a3⟩; exact ⟨c, ⟨a1, a2⟩, a3⟩
  · rintro ⟨c, ⟨a1, a2⟩, a3⟩; exact ⟨c, a1, a2, a3⟩

/-- The volume of the standard simplex. -/
noncomputable def simplexVol (κ : Type*) [Fintype κ] : ℝ≥0∞ :=
  volume {c : κ → ℝ | (∀ k, 0 ≤ c k) ∧ ∑ k, c k ≤ 1}

theorem volume_simplex [DecidableEq κ] (b : κ → κ → ℝ) {R : κ → ℝ} (hR : ∀ k, 0 < R k) :
    volume (poly R b) =
      ENNReal.ofReal (|(Matrix.of b).det| * ∏ k, (R k)⁻¹) * simplexVol κ := by
  have h1 : poly R b = Matrix.toLin' (Matrix.diagonal (fun k => (R k)⁻¹) * Matrix.of b)ᵀ ''
      {c : κ → ℝ | (∀ k, 0 ≤ c k) ∧ ∑ k, c k ≤ 1} := by
    have e : ∀ c : κ → ℝ, Matrix.toLin' (Matrix.diagonal (fun k => (R k)⁻¹) * Matrix.of b)ᵀ c =
        ∑ k, (c k * (R k)⁻¹) • b k := by
      intro c
      ext l
      simp only [Matrix.toLin'_apply, mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.diagonal_mul, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    ext x
    constructor
    · rintro ⟨c, hc, hs, rfl⟩
      refine ⟨fun k => c k * R k, ⟨fun k => mul_nonneg (hc k) (hR k).le, hs⟩, ?_⟩
      rw [e]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc, mul_inv_cancel₀ (hR k).ne', mul_one]
    · rintro ⟨c, ⟨hc, hs⟩, rfl⟩
      refine ⟨fun k => c k * (R k)⁻¹, fun k => mul_nonneg (hc k) (inv_pos.2 (hR k)).le, ?_, (e c).symm⟩
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) hs
      rw [mul_assoc, inv_mul_cancel₀ (hR k).ne', mul_one]
  rw [h1, Measure.addHaar_image_linearMap, LinearMap.det_toLin', Matrix.det_transpose,
    Matrix.det_mul, Matrix.det_diagonal, abs_mul, mul_comm |∏ k, (R k)⁻¹|,
    abs_of_nonneg (Finset.prod_nonneg fun k _ => (inv_pos.2 (hR k)).le)]
  rfl

variable [DecidableEq κ]

/-- No point `b i / R i` other than the vertices lies on a facet hyperplane. -/
def Generic (b : ι → κ → ℝ) (R : ι → ℝ) : Prop :=
  ∀ f : κ → ι, (rowM b f).det ≠ 0 → ∀ i, dual b R f ⬝ᵥ b i = R i → i ∈ range f

omit [DecidableEq κ] in
/-- Generic points of a simplex have positive coordinates. -/
theorem pos_of_notMem_bad [DecidableEq κ] {b : ι → κ → ℝ} {f : κ → ι}
    (hf : (rowM b f).det ≠ 0) {x : κ → ℝ} (hxb : x ∉ bad b) {c : κ → ℝ} (hc : ∀ k, 0 ≤ c k)
    (hx : ∑ k, c k • b (f k) = x) (k : κ) : 0 < c k := by
  refine lt_of_le_of_ne (hc k) fun h0 => ?_
  have hmem : x ∈ Submodule.span ℝ (b '' (f '' {l | l ≠ k})) := by
    rw [← hx]
    refine Submodule.sum_mem _ fun l _ => ?_
    by_cases hl : l = k
    · rw [hl, ← h0, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f l, ⟨l, hl, rfl⟩, rfl⟩)
  have htop := span_top_of_notMem hxb hmem
  have hli : LinearIndependent ℝ (fun k => b (f k)) :=
    Matrix.linearIndependent_rows_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hf))
  have := hli.notMem_span_image (s := {l | l ≠ k}) (x := k) (by simp)
  rw [image_image] at htop
  rw [htop] at this
  exact this Submodule.mem_top

theorem facet_range {b : ι → κ → ℝ} {R : ι → ℝ} (hgen : Generic b R)
    {x : κ → ℝ} (hxb : x ∉ bad b) {f g : κ → ι} (hf : Facet b R f) (hg : Facet b R g)
    (hxf : x ∈ poly (R ∘ f) (b ∘ f)) (hxg : x ∈ poly (R ∘ g) (b ∘ g)) (k : κ) :
    g k ∈ range f := by
  obtain ⟨c, hc, -, hcx⟩ := hxf
  obtain ⟨d, hd, -, hdx⟩ := hxg
  have key : ∀ (f : κ → ι) (c : κ → ℝ), ∑ k, c k • (b ∘ f) k = x → ∀ u : κ → ℝ,
      u ⬝ᵥ x = ∑ k, c k * (u ⬝ᵥ b (f k)) := by
    intro f c h u
    rw [← h, dotProduct_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [dotProduct_smul, smul_eq_mul]; rfl
  have a1 : dual b R f ⬝ᵥ x = ∑ k, c k * R (f k) := by
    rw [key f c hcx]; exact Finset.sum_congr rfl fun k _ => by rw [dual_dot hf.1]
  have a2 : dual b R g ⬝ᵥ x = ∑ k, d k * R (g k) := by
    rw [key g d hdx]; exact Finset.sum_congr rfl fun k _ => by rw [dual_dot hg.1]
  have a3 : dual b R f ⬝ᵥ x ≤ ∑ k, d k * R (g k) := by
    rw [key g d hdx]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hf.2 _) (hd k)
  have a4 : dual b R g ⬝ᵥ x ≤ ∑ k, c k * R (f k) := by
    rw [key f c hcx]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hg.2 _) (hc k)
  have a5 : ∑ k, d k * (dual b R f ⬝ᵥ b (g k)) = ∑ k, d k * R (g k) := by
    rw [← key g d hdx]; linarith
  have a6 := (Finset.sum_eq_sum_iff_of_le
    fun k _ => mul_le_mul_of_nonneg_left (hf.2 (g k)) (hd k)).1 a5 k (Finset.mem_univ k)
  exact hgen f hf.1 (g k)
    (mul_left_cancel₀ (pos_of_notMem_bad hg.1 hxb hd hdx k).ne' a6)

theorem facet_perm {b : ι → κ → ℝ} {R : ι → ℝ} {f : κ → ι} (hf : Facet b R f)
    (σ : Equiv.Perm κ) : Facet b R (f ∘ σ) := by
  have hd : (rowM b (f ∘ σ)).det ≠ 0 := by
    have : rowM b (f ∘ σ) = (rowM b f).submatrix σ id := rfl
    rw [this, Matrix.det_permute]
    refine mul_ne_zero ?_ hf.1
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have : dual b R f = dual b R (f ∘ σ) := dual_unique hd fun k => dual_dot hf.1 (σ k)
  exact ⟨hd, this ▸ hf.2⟩

omit [Fintype ι] [DecidableEq κ] in
theorem poly_perm (b : ι → κ → ℝ) (R : ι → ℝ) (f : κ → ι) (σ : Equiv.Perm κ) :
    poly (R ∘ f ∘ σ) (b ∘ f ∘ σ) = poly (R ∘ f) (b ∘ f) := by
  ext x
  constructor
  · rintro ⟨c, hc, hs, hx⟩
    refine ⟨c ∘ σ.symm, fun k => hc _, ?_, ?_⟩
    · rw [← Equiv.sum_comp σ]; simpa using hs
    · rw [← Equiv.sum_comp σ]; simpa using hx
  · rintro ⟨c, hc, hs, hx⟩
    refine ⟨c ∘ σ, fun k => hc _, ?_, ?_⟩
    · rw [← Equiv.sum_comp σ] at hs; simpa using hs
    · rw [← Equiv.sum_comp σ] at hx; simpa using hx

open Classical in
theorem count_facets {b : ι → κ → ℝ} {R : ι → ℝ} (hR : ∀ i, 0 < R i) (hgen : Generic b R)
    {x : κ → ℝ} (hxb : x ∉ bad b) :
    ((Fintype.card κ).factorial : ℝ≥0∞) * (poly R b).indicator 1 x =
      ∑ f : κ → ι, if Facet b R f then (poly (R ∘ f) (b ∘ f)).indicator 1 x else 0 := by
  have hsub : ∀ f : κ → ι, x ∈ poly (R ∘ f) (b ∘ f) → Function.Injective f → x ∈ poly R b := by
    rintro f ⟨c, hc, hs, hx⟩ hfi
    have e : ∀ k, (∑ l, if f l = f k then c l else 0) = c k := fun k => by
      simp [hfi.eq_iff]
    have e0 : ∀ i, (∀ k, f k ≠ i) → (∑ l, if f l = i then c l else 0) = 0 := fun i hi =>
      Finset.sum_eq_zero fun l _ => if_neg (hi l)
    refine ⟨fun i => ∑ l, if f l = i then c l else 0,
      fun i => Finset.sum_nonneg fun l _ => by split_ifs; exacts [hc l, le_rfl], ?_, ?_⟩
    · rw [← sum_comp_inj hfi _ fun i hi => by simp only [e0 i hi, zero_mul]]
      simp only [e]; exact hs
    · rw [← sum_comp_inj hfi _ fun i hi => by simp only [e0 i hi, zero_smul]]
      simp only [e]; exact hx
  by_cases hx : x ∈ poly R b
  · obtain ⟨f, hf, hxf⟩ := exists_facet hR hx hxb
    rw [indicator_of_mem hx, Pi.one_apply, mul_one]
    have hfi := inj_of_det hf.1
    have : ∀ g : κ → ι, (if Facet b R g then (poly (R ∘ g) (b ∘ g)).indicator
        (1 : (κ → ℝ) → ℝ≥0∞) x else 0) =
        if g ∈ Finset.univ.image (fun σ : Equiv.Perm κ => f ∘ σ) then 1 else 0 := by
      intro g
      by_cases hg : g ∈ Finset.univ.image (fun σ : Equiv.Perm κ => f ∘ σ)
      · rw [if_pos hg]
        obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hg
        rw [if_pos (facet_perm hf σ), indicator_of_mem (by rw [poly_perm]; exact hxf), Pi.one_apply]
      · rw [if_neg hg]
        by_cases hgF : Facet b R g
        · rw [if_pos hgF]
          refine indicator_of_notMem (fun hxg => hg ?_) _
          choose s hs using facet_range hgen hxb hf hgF hxf hxg
          have hsi : Function.Injective s := fun a c h =>
            inj_of_det hgF.1 (by rw [← hs a, ← hs c, h])
          refine Finset.mem_image.2 ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.1 hsi),
            Finset.mem_univ _, funext hs⟩
        · rw [if_neg hgF]
    rw [Finset.sum_congr rfl fun g _ => this g, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_perm,
      nsmul_eq_mul, mul_one]
    intro σ τ h
    ext k
    exact hfi (congrFun h k)
  · rw [indicator_of_notMem hx, mul_zero]
    refine (Finset.sum_eq_zero fun f _ => ?_).symm
    split_ifs with hf
    · exact indicator_of_notMem (fun h => hx (hsub f h (inj_of_det hf.1))) _
    · rfl

open Classical in
theorem volume_poly {b : ι → κ → ℝ} {R : ι → ℝ} (hR : ∀ i, 0 < R i) (hgen : Generic b R) :
    ((Fintype.card κ).factorial : ℝ≥0∞) * volume (poly R b) =
      ∑ f : κ → ι, if Facet b R f then
        ENNReal.ofReal (|(rowM b f).det| * ∏ k, (R (f k))⁻¹) * simplexVol κ else 0 := by
  have hm : MeasurableSet (poly R b) := (isCompact_poly hR).measurableSet
  have hmf : ∀ f : κ → ι, MeasurableSet (poly (R ∘ f) (b ∘ f)) :=
    fun f => (isCompact_poly fun k => hR (f k)).measurableSet
  rw [← lintegral_indicator_one hm, ← lintegral_const_mul _ (measurable_one.indicator hm)]
  have hae : ∀ᵐ x : κ → ℝ, x ∉ bad b := measure_eq_zero_iff_ae_notMem.1 (volume_bad b)
  rw [lintegral_congr_ae (hae.mono fun x hx => count_facets hR hgen hx), lintegral_finsetSum]
  · refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs with hf
    · rw [lintegral_indicator_one (hmf f), volume_simplex (b ∘ f) (R := R ∘ f) fun k => hR (f k)]; rfl
    · exact lintegral_zero
  · intro f _
    split_ifs
    · exact measurable_one.indicator (hmf f)
    · exact measurable_const

end LpZonoid
