module

public import FourDimensions.Internal.Rational.KernelApprox
public import FourDimensions.Internal.Rational.Recovery

/-! # Uniform approximation of the initial operator in Proposition 6.1

Taking a marked polynomial approximant of the initial spherical function
preserves the normalization. Tangential derivative control gives global
derivative control after stereographic substitution, so ellipticity persists.
This step concerns approximation before the simultaneous correction of the
operator and profile.
-/

public section
noncomputable section
set_option autoImplicit false
open Metric
open scoped ContDiff RealInnerProductSpace
namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First rotation derivatives control the differential on the tangent space. -/
theorem RotationBound.tangent {j : ℕ} (hj : 1 ≤ j) {f : E → ℝ} {C : ℝ}
    (hb : RotationBound j f C) (hC : 0 ≤ C) (x : E) (hx : ‖x‖ = 1)
    (v : E) (hv : ⟪x, v⟫ = 0) :
    ‖fderiv ℝ f x v‖ ≤ 2 * C * ‖v‖ := by
  have hrot (A : E →L[ℝ] E) (hs : ∀ z, ⟪z, A z⟫ = 0) (hm : ‖A‖ ≤ 1) :
      |rotationDerivative A f x| ≤ C :=
    hb [A] hj (by simpa using And.intro hs hm) x hx
  have ht := rotationDerivative_le hrot _ (planeGenerator_skew x v)
  rw [rotationDerivative, planeGenerator_tangent hx hv] at ht
  rw [Real.norm_eq_abs]
  refine ht.trans ((mul_le_mul_of_nonneg_right (planeGenerator_norm x v) hC).trans ?_)
  rw [hx]
  exact le_of_eq (by ring)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type*} [Fintype ι]

/-- Global value and derivative approximation after pullback from the sphere.
The allowed polynomial accuracy also accounts for ellipticity. -/
theorem stereo_polynomial_approximation
    (A : Sym →L[ℝ] E) (hA : ∀ V, ‖A V‖ ≤ ‖V‖)
    {F : Sym → ℝ} (hf : ContDiff ℝ ∞ F) (he : elliptic F)
    {q₀ : WithLp 2 (E × ℝ) → ℝ} (h₀ : ContDiff ℝ ∞ q₀)
    (ho : q₀ (stereo 0) = 0) (hr : ∀ M, F M = tr M / 4 + q₀ (stereo (A M)))
    (b : OrthonormalBasis ι ℝ (WithLp 2 (E × ℝ))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : MvPolynomial ι ℝ,
      let q := fun z => MvPolynomial.eval (fun i => ⟪b i, z⟫) p
      let G := fun M => tr M / 4 + q (stereo (A M))
      q (stereo 0) = 0 ∧ elliptic G ∧ ContDiff ℝ ∞ G ∧
      ∀ M, |G M - F M| < δ ∧ ‖fderiv ℝ G M - fderiv ℝ F M‖ < δ := by
  obtain ⟨r, hrpos, hs⟩ := stereo_tolerance A hA hf he h₀ hr
  let ε := min (r / 2) (δ / 8)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεr : 2 * ε ≤ r := by linarith only [show ε ≤ r / 2 from min_le_left _ _]
  have hεδ : ε ≤ δ / 8 := min_le_right _ _
  let o : ↥(sphere (0 : WithLp 2 (E × ℝ)) 1) := ⟨stereo 0, by simp [stereo_norm]⟩
  have h₂ : ContDiff ℝ (↑(1 + 1 : ℕ) : ℕ∞ω) q₀ := h₀.of_le (by simp)
  obtain ⟨p, hp, hb⟩ := rotation_polynomial_approximation b (j := 1) h₂ o ho hε
  let q := fun z => MvPolynomial.eval (fun i => ⟪b i, z⟫) p
  let G := fun M => tr M / 4 + q (stereo (A M))
  have hq : ContDiff ℝ ∞ q := basis_polynomial_contDiff b p ∞
  have hg : ContDiff ℝ ∞ G :=
    (trCLM.contDiff.div_const 4).add (hq.comp (stereo_smooth.comp A.contDiff))
  have ht (z : WithLp 2 (E × ℝ)) (hz : ‖z‖ = 1) (v : WithLp 2 (E × ℝ))
      (hv : ⟪z, v⟫ = 0) : ‖fderiv ℝ (q - q₀) z v‖ ≤ 2 * ε * ‖v‖ :=
    hb.tangent le_rfl hε.le z hz v hv
  refine ⟨p, hp, hs q hq (fun z hz v hv => (ht z hz v hv).trans
    (mul_le_mul_of_nonneg_right hεr (norm_nonneg _))), hg, ?_⟩
  intro M
  constructor
  · have hu : |q (stereo (A M)) - q₀ (stereo (A M))| ≤ ε :=
      hb [] (by simp) (by simp) _ (stereo_norm _)
    change |G M - F M| < δ
    rw [hr, show G M = _ + _ from rfl, add_sub_add_left_eq_sub]
    exact hu.trans_lt (by linarith)
  · have hd := stereo_derivative_error A hA (hq.differentiable (by simp))
      (h₀.differentiable (by simp)) (hf.differentiable (by simp))
      (hg.differentiable (by simp)) hr (fun _ => rfl) (by positivity) ht M
    exact hd.trans_lt (by linarith)

/-- A coordinate-free choice of polynomial, with a finite linear coordinate
family recorded for subsequent rational substitution. -/
theorem stereo_coordinate_approximation
    (A : Sym →L[ℝ] E) (hA : ∀ V, ‖A V‖ ≤ ‖V‖)
    {F : Sym → ℝ} (hf : ContDiff ℝ ∞ F) (he : elliptic F)
    {q₀ : WithLp 2 (E × ℝ) → ℝ} (h₀ : ContDiff ℝ ∞ q₀)
    (ho : q₀ (stereo 0) = 0) (hr : ∀ M, F M = tr M / 4 + q₀ (stereo (A M)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (l : Fin n → WithLp 2 (E × ℝ) →L[ℝ] ℝ) (p : MvPolynomial (Fin n) ℝ),
      let q := fun z => MvPolynomial.eval (fun i => l i z) p
      let G := fun M => tr M / 4 + q (stereo (A M))
      q (stereo 0) = 0 ∧ elliptic G ∧ ContDiff ℝ ∞ G ∧
      ∀ M, |G M - F M| < δ ∧ ‖fderiv ℝ G M - fderiv ℝ F M‖ < δ := by
  let b := stdOrthonormalBasis ℝ (WithLp 2 (E × ℝ))
  obtain ⟨p, h⟩ := stereo_polynomial_approximation A hA hf he h₀ ho hr b hδ
  exact ⟨_, fun i => innerSL ℝ (b i), p, h⟩

/-- The initial operator admits globally uniformly close, normalized, pole-free
rational approximants. Each approximant is elliptic and invariant under all
translations by the prescribed trace-free subspace. -/
theorem rational_approximation (W : Submodule ℝ Sym) (hw : ∀ Z ∈ W, tr Z = 0)
    {F : Sym → ℝ} (hf : ContDiff ℝ ∞ F) (he : elliptic F)
    (hg : ∃ g : ↥(normalSpace W) → ℝ, (∀ M, F M = tr M / 4 + g (project W M)) ∧
      ∃ R k : ℝ, 0 < R ∧ ∀ y, R ≤ ‖y‖ → g y = k) (h0 : F 0 = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : Sym → ℝ, elliptic G ∧ ContDiff ℝ ∞ G ∧ rational_no_poles G ∧ G 0 = 0 ∧
      (∀ M Z, Z ∈ W → G (M + Z) = G M) ∧
      ∀ M, |G M - F M| < δ ∧ ‖fderiv ℝ G M - fderiv ℝ F M‖ < δ := by
  obtain ⟨q₀, h₀, ho, hr⟩ := stereo_representation W hf hg h0
  obtain ⟨n, l, p, hp, hel, hs, hd⟩ := @stereo_coordinate_approximation
    ↥(normalSpace W) inferInstance inferInstance inferInstance inferInstance inferInstance
    (project W) (normalSpace W).norm_orthogonalProjectionOnto_apply_le
    F hf he q₀ h₀ ho hr δ hδ
  let q := fun z => MvPolynomial.eval (fun i => l i z) p
  exact ⟨_, hel, hs, rational_stereo_operator W l p,
    stereo_operator_zero W q hp, stereo_operator_translate W hw q, hd⟩

end FourDimensions.Internal
end
end
