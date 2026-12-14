module

public import FourDimensions.Internal.Rational.FiniteSphere
public import FourDimensions.Internal.Rational.Approximate

/-! # Exact rational interpolation for finite images in Proposition 6.1

At finitely many nodes the profile can be left unchanged. Interpolate
the smooth ambient representative exactly on the stereographic image
and at the marked point while keeping the tangential error small.
-/

public section
noncomputable section
set_option autoImplicit false
open Set Metric
open scoped RealInnerProductSpace ContDiff
namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A polynomial with the marked zero, the prescribed values, and a
uniform bound for all first derivatives along the sphere. -/
theorem tangent_finite_interpolation {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {q₀ : E → ℝ} (hf : ContDiff ℝ ∞ q₀) (o : E) (ho : ‖o‖ = 1) (hz : q₀ o = 0)
    {I : Type*} [Finite I] (J : I → E) (hJ : ∀ i, ‖J i‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : MvPolynomial ι ℝ,
      let q := fun z => MvPolynomial.eval (fun i => ⟪b i, z⟫) p
      q o = 0 ∧ (∀ i, q (J i) = q₀ (J i)) ∧
      ∀ z, ‖z‖ = 1 → ∀ v, ⟪z, v⟫ = 0 → ‖fderiv ℝ (q - q₀) z v‖ ≤ δ * ‖v‖ := by
  classical
  let s := insert o (finite_range J).toFinset
  have hs : ∀ z ∈ s, ‖z‖ = 1 := by
    intro z h
    rcases Finset.mem_insert.mp h with rfl | h'
    · exact ho
    · obtain ⟨i, rfl⟩ := (finite_range J).mem_toFinset.mp h'
      exact hJ i
  have h₂ : ContDiff ℝ (↑(1 + 1 : ℕ) : ℕ∞ω) q₀ := hf.of_le (by simp)
  obtain ⟨p, hp, he⟩ := rotation_finite_interpolation b (j := 1) h₂
    ⟨o, by simp [ho]⟩ hz s hs (half_pos hδ)
  refine ⟨p, (hp _ (Finset.mem_insert_self o _)).trans hz, fun i => hp _ ?_, ?_⟩
  · exact Finset.mem_insert_of_mem ((finite_range J).mem_toFinset.mpr (mem_range_self i))
  · intro z hz' v hv
    have hd := he.tangent le_rfl (half_pos hδ).le z hz' v hv
    rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hd

/-- Select coordinates before passing to the normal space. The corrected
polynomial preserves all initial values at the chosen matrices. -/
theorem stereo_finite_interpolation (A : Sym →L[ℝ] E) (hA : ∀ V, ‖A V‖ ≤ ‖V‖)
    {F : Sym → ℝ} (hf : ContDiff ℝ ∞ F) (he : elliptic F)
    {q₀ : WithLp 2 (E × ℝ) → ℝ} (h₀ : ContDiff ℝ ∞ q₀)
    (ho : q₀ (stereo 0) = 0) (hr : ∀ M, F M = tr M / 4 + q₀ (stereo (A M)))
    {I : Type*} [Finite I] (J : I → Sym) :
    ∃ (n : ℕ) (l : Fin n → WithLp 2 (E × ℝ) →L[ℝ] ℝ) (p : MvPolynomial (Fin n) ℝ),
      let q := fun z => MvPolynomial.eval (fun i => l i z) p
      let G := fun M => tr M / 4 + q (stereo (A M))
      q (stereo 0) = 0 ∧ elliptic G ∧ ∀ i, G (J i) = F (J i) := by
  let b := stdOrthonormalBasis ℝ (WithLp 2 (E × ℝ))
  obtain ⟨δ, hδ, hs⟩ := stereo_tolerance A hA hf he h₀ hr
  obtain ⟨p, hp, hJ, hd⟩ := tangent_finite_interpolation b h₀ _ (stereo_norm 0) ho
    (fun i => stereo (A (J i))) (fun _ => stereo_norm _) hδ
  refine ⟨_, fun i => innerSL ℝ (b i), p, hp, hs _ (basis_polynomial_contDiff b p ∞) hd, ?_⟩
  intro i
  exact (congrArg (fun y => tr (J i) / 4 + y) (hJ i)).trans (hr _).symm

/-- Rational interpolation on any finite set of zeros of the initial
operator. Repeated projected nodes are allowed, and each constraint
includes every translate by the trace-free subspace. -/
theorem rational_finite_interpolation (W : Submodule ℝ Sym) (hw : ∀ Z ∈ W, tr Z = 0)
    {F : Sym → ℝ} (hf : ContDiff ℝ ∞ F) (he : elliptic F)
    (hg : ∃ g : ↥(normalSpace W) → ℝ, (∀ M, F M = tr M / 4 + g (project W M)) ∧
      ∃ R k : ℝ, 0 < R ∧ ∀ y, R ≤ ‖y‖ → g y = k) (h0 : F 0 = 0)
    {I : Type*} [Finite I] (J : I → Sym) (hj : ∀ i, F (J i) = 0) :
    ∃ G : Sym → ℝ, elliptic G ∧ rational_no_poles G ∧ G 0 = 0 ∧
      ∀ i, ∀ Z ∈ W, G (J i + Z) = 0 := by
  obtain ⟨q₀, h₀, ho, hr⟩ := stereo_representation W hf hg h0
  obtain ⟨n, l, p, hp, hel, hJ⟩ := @stereo_finite_interpolation
    ↥(normalSpace W) inferInstance inferInstance inferInstance inferInstance inferInstance
    (project W) (normalSpace W).norm_orthogonalProjectionOnto_apply_le
    F hf he q₀ h₀ ho hr I _ J
  let q := fun z => MvPolynomial.eval (fun i => l i z) p
  exact ⟨_, hel, rational_stereo_operator W l p, stereo_operator_zero W q hp, fun i Z hz =>
    (stereo_operator_translate W hw q _ Z hz).trans ((hJ i).trans (hj i))⟩

end FourDimensions.Internal
end
end
