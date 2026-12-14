module

public import FourDimensions.Internal.Geometry.Data

/-! # Differentiating identities restricted to the sphere -/

public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace FourDimensions.Internal

/-- Every real tangent to the unit sphere is realized by a normalized straight line. -/
theorem unit_curve {n : ℕ} (x X : Rn n) (hx : ‖x‖ = 1) (ho : ⟪x, X⟫ = 0) :
    ∃ c : ℝ → Rn n, c 0 = x ∧ (∀ t, ‖c t‖ = 1) ∧ HasDerivAt c X 0 := by
  let d := fun t : ℝ => x + t • X
  have hd : HasDerivAt d X 0 := by
    simpa [d] using (((hasDerivAt_id' (0 : ℝ)).smul_const X).const_add x)
  have hsq (t : ℝ) : ‖d t‖ ^ 2 = 1 + t ^ 2 * ‖X‖ ^ 2 := by
    simp [d, norm_add_sq_real, real_inner_smul_right, ho, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, hx]
  have hn (t : ℝ) : ‖d t‖ ≠ 0 := by
    have hpos : 0 < ‖d t‖ ^ 2 := by rw [hsq]; positivity
    exact fun h => by simp [h] at hpos
  refine ⟨fun t => ‖d t‖⁻¹ • d t, by simp [d, hx], ?_, ?_⟩
  · intro t
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (hn t)]
  · have hn' : HasDerivAt (fun t => ‖d t‖) 0 0 := by
      have he := ((((hasDerivAt_id' (0 : ℝ)).fun_pow 2).mul_const (‖X‖ ^ 2)).const_add 1).sqrt
        (by norm_num)
      simp only [← hsq, Real.sqrt_sq (norm_nonneg _)] at he
      simpa using he
    have he := (hn'.inv (hn 0)).smul hd
    simp only [Pi.inv_apply, show d 0 = x by simp [d], hx, inv_one, one_smul, zero_div, neg_zero,
      zero_smul, add_zero] at he
    exact he

/-- Derivatives of functions agreeing on the sphere coincide along tangent vectors. -/
theorem tangent_deriv_eq {n : ℕ} {x X : Rn n} {f g : Rn n → ℝ}
    (hx : ‖x‖ = 1) (ho : ⟪x, X⟫ = 0) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (eq : ∀ y, ‖y‖ = 1 → f y = g y) :
    fderiv ℝ f x X = fderiv ℝ g x X := by
  obtain ⟨c, h0, h1, hd⟩ := unit_curve x X hx ho
  have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h0.symm
  have k := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h0.symm
  rw [show f ∘ c = g ∘ c from funext fun t => eq _ (h1 t)] at h
  exact h.unique k

/-- Differentiability of the unrestricted planar polynomial. -/
theorem planar_diff (x : Rn 4) : DifferentiableAt ℝ planar x := by
  have pr (i : Fin 4) : DifferentiableAt ℝ (fun y : Rn 4 => y i) x :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i).differentiableAt
  apply differentiableAt_euclidean.mpr
  intro i
  fin_cases i
  · change DifferentiableAt ℝ Y1 x
    unfold Y1
    simp only [Complex.sq_norm, Complex.normSq_apply, xi, eta]
    fun_prop
  · change DifferentiableAt ℝ Y2 x
    unfold Y2
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, xi, eta]
    fun_prop

private theorem disk_diff (h : Rn 2) :
    DifferentiableAt ℝ P h ∧ DifferentiableAt ℝ diskMap h := by
  have pr (i : Fin 2) : DifferentiableAt ℝ (fun y : Rn 2 => y i) h :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 h i).differentiableAt
  have hp : DifferentiableAt ℝ P h := ((pr 0).pow 2).sub ((pr 1).pow 2)
  have half : DifferentiableAt ℝ (fun x => P x / 2) h := by
    simp_rw [div_eq_mul_inv]
    exact hp.mul_const _
  refine ⟨hp, differentiableAt_euclidean.mpr ?_⟩
  intro i
  fin_cases i
  · exact (pr 0).add (half.mul (pr 0))
  · exact (pr 1).neg.add (half.mul (pr 1))

/-- Derivative of the phase-independent term applied to a tangent. -/
theorem fixed_part_deriv (x X : Rn 4) (s t : ℝ) :
    let f := fun y => fixedPart (planar y) s t
    let h := planar x
    let d := fderiv ℝ planar x X
    DifferentiableAt ℝ f x ∧
    fderiv ℝ f x X = -fderiv ℝ P h d * (s ^ 2 + t ^ 2) +
      (fderiv ℝ diskMap h d) 0 * (s ^ 2 - t ^ 2) + (fderiv ℝ diskMap h d) 1 * (2 * s * t) := by
  obtain ⟨hp, hb⟩ := disk_diff (planar x)
  have hd := (planar_diff x).hasFDerivAt
  have hP := hp.hasFDerivAt.comp x hd
  have hB (i : Fin 2) := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (diskMap (planar x)) i).comp
    x (hb.hasFDerivAt.comp x hd)
  have he := ((hP.neg.mul_const (s ^ 2 + t ^ 2)).add
    ((hB 0).mul_const (s ^ 2 - t ^ 2))).add ((hB 1).mul_const (2 * s * t))
  refine ⟨he.differentiableAt, ?_⟩
  dsimp only
  have hh := DFunLike.congr_fun he.fderiv X
  exact hh.trans (by simp [mul_comm])

end FourDimensions.Internal
end
end
