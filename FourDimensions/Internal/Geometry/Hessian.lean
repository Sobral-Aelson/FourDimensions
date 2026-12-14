module

public import FourDimensions.Internal.Geometry.Lines

/-! # Hessian of the homogeneous profile in §3

Restrict to a real affine line, differentiate the two quotients, and
identify the result with the Fréchet Hessian on the diagonal.
-/

public section
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped RealInnerProductSpace ComplexConjugate

namespace FourDimensions.Internal

/-- The total representative agrees with the manuscript profile off zero. -/
theorem homogeneous_agrees (x : Punctured) : homogeneous x.val = base x := by
  have hn : ‖x.val‖ ≠ 0 := norm_ne_zero_iff.mpr x.property
  simp [homogeneous, base, P, hopf]
  field_simp

/-- Smoothness of the total representative at every unit lift. -/
theorem homogeneous_smooth (x : Rn 4) (hx : ‖x‖ = 1) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n homogeneous x := by
  have pr (i : Fin 4) : ContDiff ℝ n (fun y : Rn 4 => y i) :=
    contDiff_euclidean.mp (contDiff_id (E := Rn 4)) i
  have h₁ : ContDiff ℝ n Y1 := by
    unfold Y1
    simp only [Complex.sq_norm, Complex.normSq_apply, xi, eta]
    fun_prop
  have h₂ : ContDiff ℝ n Y2 := by
    unfold Y2
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, xi, eta]
    fun_prop
  have hN : ContDiff ℝ n (fun y : Rn 4 => ‖y‖ ^ 2) := contDiff_id.norm_sq ℝ
  exact ((h₁.pow 2).sub (h₂.pow 2)).contDiffAt.div
    (contDiffAt_const.mul hN.contDiffAt) (by simp [hx])

private def quad (a b c t : ℝ) : ℝ := a + 2 * b * t + c * t ^ 2

private lemma quad_deriv (a b c t : ℝ) :
    HasDerivAt (quad a b c) (2 * b + 2 * c * t) t := by
  have h := hasDerivAt_id' t
  convert ((h.const_mul (2 * b)).const_add a).add ((h.fun_pow 2).const_mul c) using 1
  · rfl
  · norm_num
    ring

private lemma line_Y1 (x v : Rn 4) (t : ℝ) :
    Y1 (x + t • v) = quad (Y1 x) (polOne x v) (Y1 v) t := by
  simp [Y1, quad, polOne, xi, eta, Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma line_Y2 (x v : Rn 4) (t : ℝ) :
    Y2 (x + t • v) = quad (Y2 x) (polTwo x v) (Y2 v) t := by
  simp [Y2, quad, polTwo, xi, eta]
  ring

private lemma line_norm (x v : Rn 4) (hx : ‖x‖ = 1) (t : ℝ) :
    ‖x + t • v‖ ^ 2 = quad 1 ⟪x, v⟫ (‖v‖ ^ 2) t := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, hx]
  unfold quad
  ring

private lemma quad_deriv₂ (b c : ℝ) : HasDerivAt (fun t => 2 * b + 2 * c * t) (2 * c) 0 := by
  simpa only [mul_one] using (((hasDerivAt_id' (0 : ℝ)).const_mul (2 * c)).const_add (2 * b))

private lemma quotient_on_line (a b c d e f g k : ℝ) :
    deriv (deriv (fun t => (quad a b c t ^ 2 - quad d e f t ^ 2) /
      (4 * quad 1 g k t))) 0 =
      a * c - d * f - (a ^ 2 - d ^ 2) / 2 * k +
        2 * ((b - a * g) ^ 2 - (e - d * g) ^ 2) := by
  let A := quad a b c
  let B := quad d e f
  let N := quad 1 g k
  let U := fun t => A t ^ 2 - B t ^ 2
  let V := fun t => 4 * N t
  let U' := fun t => 2 * A t * (2 * b + 2 * c * t) - 2 * B t * (2 * e + 2 * f * t)
  let V' := fun t => 4 * (2 * g + 2 * k * t)
  have hU (t : ℝ) : HasDerivAt U (U' t) t := by
    have hp := ((quad_deriv a b c t).fun_pow 2).sub ((quad_deriv d e f t).fun_pow 2)
    norm_num at hp
    exact hp
  have hV (t : ℝ) : HasDerivAt V (V' t) t := (quad_deriv 1 g k t).const_mul 4
  have h0 : V 0 ≠ 0 := by norm_num [V, N, quad]
  have eq : deriv (U / V) =ᶠ[𝓝 0] fun t =>
      (U' t * V t - U t * V' t) / V t ^ 2 := by
    filter_upwards [(hV 0).continuousAt.eventually_ne h0] with t ht
    exact ((hU t).div (hV t) ht).deriv
  have hU' := (((quad_deriv a b c 0).const_mul 2).mul (quad_deriv₂ b c)).sub
    (((quad_deriv d e f 0).const_mul 2).mul (quad_deriv₂ e f))
  have hV' := (quad_deriv₂ g k).const_mul 4
  have h := ((hU'.mul (hV 0)).sub ((hU 0).mul hV')).div ((hV 0).fun_pow 2)
    (pow_ne_zero _ h0)
  refine eq.deriv_eq.trans (h.deriv.trans ?_)
  norm_num [U, V, U', V', A, B, N, quad]
  ring

/-- Diagonal of the homogeneous Hessian at a unit lift, before cone restriction. -/
theorem homogeneous_hessian (x v : Rn 4) (hx : ‖x‖ = 1) :
    fderiv ℝ (fderiv ℝ homogeneous) x v v =
      Y1 x * Y1 v - Y2 x * Y2 v - (Y1 x ^ 2 - Y2 x ^ 2) / 2 * ‖v‖ ^ 2 +
        2 * ((polOne x v - Y1 x * ⟪x, v⟫) ^ 2 - (polTwo x v - Y2 x * ⟪x, v⟫) ^ 2) := by
  rw [hessian_on_line homogeneous x v (homogeneous_smooth x hx)]
  simp_rw [homogeneous, line_Y1 x v, line_Y2 x v, line_norm x v hx]
  exact quotient_on_line _ _ _ _ _ _ _ _

end FourDimensions.Internal
end
end
