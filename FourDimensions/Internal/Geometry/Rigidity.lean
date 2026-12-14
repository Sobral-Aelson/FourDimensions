module

public import FourDimensions.Internal.Geometry.Data

/-! # Rigidity of the oscillatory part of the homogeneous Hessian

We recover the complex line of the lift from the three coefficients of the real
quadratic. On this line, the scalar factor has conjugate degree four and the
quadratic has degree two.
-/

public section
noncomputable section
set_option autoImplicit false

open scoped RealInnerProductSpace ComplexConjugate
namespace FourDimensions.Internal

private lemma unit_identity (x : Rn 4) (hx : ‖x‖ = 1) :
    xi x * conj (xi x) + eta x * conj (eta x) = 1 := by
  rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, ← Complex.ofReal_one,
    Complex.ofReal_inj, Complex.normSq_apply, Complex.normSq_apply]
  have h := EuclideanSpace.real_norm_sq_eq x
  rw [hx, Fin.sum_univ_four] at h
  change x 0 * x 0 + x 1 * x 1 + (x 2 * x 2 + x 3 * x 3) = 1
  linarith only [h]

private lemma proportional (x y : Rn 4) (hx : ‖x‖ = 1)
    (hd : xi x * eta y - eta x * xi y = 0) :
    ∃ c : ℂ, xi y = c * xi x ∧ eta y = c * eta x := by
  have hu := unit_identity x hx
  refine ⟨xi y * conj (xi x) + eta y * conj (eta x), ?_, ?_⟩
  · linear_combination -xi y * hu - conj (eta x) * hd
  · linear_combination -eta y * hu + conj (xi x) * hd

private lemma lift_ext {x y : Rn 4} (h₁ : xi x = xi y) (h₂ : eta x = eta y) : x = y := by
  ext i
  fin_cases i
  · exact congrArg Complex.re h₁
  · exact congrArg Complex.im h₁
  · exact congrArg Complex.re h₂
  · exact congrArg Complex.im h₂

private lemma nonzero_swing (x : Rn 4) (hx : ‖x‖ = 1) (hn : oscFactor x ≠ 0) :
    ∃ s t : ℝ, swing x s t ≠ 0 := by
  by_cases h : xi x = 0
  · have h' : eta x ≠ 0 := by
      intro he
      have hunit := unit_identity x hx
      simp only [h, he, zero_mul, add_zero, zero_ne_one] at hunit
    refine ⟨1, 0, ?_⟩
    simpa only [swing, Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one, zero_sub,
      neg_sq] using mul_ne_zero hn (pow_ne_zero 2 h')
  · refine ⟨0, 1, ?_⟩
    simpa only [swing, Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one, sub_zero]
      using mul_ne_zero hn (pow_ne_zero 2 h)

private lemma determinant_eq_zero (u v a b g k : ℂ) (hg : g ≠ 0)
    (h₀ : g * u ^ 2 = k * a ^ 2) (h₁ : g * v ^ 2 = k * b ^ 2)
    (h₂ : g * (u - v) ^ 2 = k * (a - b) ^ 2) :
    u * b - v * a = 0 := by
  have ht : g * (u * b - v * a) ^ 2 = 0 := by
    linear_combination (b ^ 2 - a * b) * h₀ + (a ^ 2 - a * b) * h₁ + a * b * h₂
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left hg)

private lemma swing_scale (x y : Rn 4) (c : ℂ)
    (h₁ : xi y = c * xi x) (h₂ : eta y = c * eta x) (s t : ℝ) :
    swing y s t = (conj c ^ 4 * c ^ 2) * swing x s t := by
  unfold swing oscFactor
  rw [h₁, h₂, map_mul, map_mul]
  ring

/-- Equal nonzero oscillatory forms at unit lifts determine the same projective point. -/
theorem swing_eq_imp (x y : Rn 4) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hn : oscFactor x ≠ 0)
    (hs : ∀ s t : ℝ, swing x s t = swing y s t) : x = y ∨ x = -y := by
  have hd : xi x * eta y - eta x * xi y = 0 := by
    apply determinant_eq_zero _ _ _ _ (oscFactor x) (oscFactor y) hn
    · simpa only [swing, Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one, sub_zero]
        using hs 0 1
    · simpa only [swing, Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one, zero_sub,
        neg_sq] using hs 1 0
    · simpa only [swing, Complex.ofReal_one, mul_one] using hs 1 1
  obtain ⟨c, h₁, h₂⟩ := proportional x y hx hd
  have hc : c * conj c = 1 := by
    have hu := unit_identity y hy
    rw [h₁, h₂, map_mul, map_mul] at hu
    linear_combination hu - c * conj c * unit_identity x hx
  obtain ⟨s, t, hst⟩ := nonzero_swing x hx hn
  have he : conj c ^ 4 * c ^ 2 = 1 := by
    apply mul_right_cancel₀ hst
    rw [← swing_scale x y c h₁ h₂, hs s t, one_mul]
  have hc₂ : c ^ 2 = 1 := by
    calc
      c ^ 2 = c ^ 2 * (conj c ^ 4 * c ^ 2) := by rw [he, mul_one]
      _ = (c * conj c) ^ 4 := by ring
      _ = 1 := by rw [hc, one_pow]
  rcases sq_eq_one_iff.mp hc₂ with hc' | hc'
  · left
    symm
    exact lift_ext (by rw [h₁, hc', one_mul]) (by rw [h₂, hc', one_mul])
  · right
    apply lift_ext
    · change xi x = -xi y
      rw [h₁, hc', neg_one_mul, neg_neg]
    · change eta x = -eta y
      rw [h₂, hc', neg_one_mul, neg_neg]

private def coordMap (i j : Fin 4) : Rn 4 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun x := ⟨x i, x j⟩
      map_add' := by intro x y; rfl
      map_smul' := by
        intro a x
        apply Complex.ext <;> simp }

private def coordBar (i j : Fin 4) : Rn 4 →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp (coordMap i j)

private lemma factor_deriv (x X : Rn 4) :
    DifferentiableAt ℝ oscFactor x ∧
    ∀ c : ℂ, xi X = c * xi x → eta X = c * eta x →
      fderiv ℝ oscFactor x X = 4 * conj c * oscFactor x := by
  have e₁ := (coordBar 0 1).hasFDerivAt (x := x)
  have e₂ := (coordBar 2 3).hasFDerivAt (x := x)
  have h := (((e₁.const_mul (2 : ℂ)).mul e₂).pow 2).sub (((e₁.pow 2).sub (e₂.pow 2)).pow 2)
  have hd : DifferentiableAt ℝ oscFactor x := h.differentiableAt
  refine ⟨hd, ?_⟩
  intro c h₁ h₂
  have he := DFunLike.congr_fun (hd.hasFDerivAt.unique h) X
  norm_num [nsmul_eq_mul] at he
  rw [he]
  unfold oscFactor
  have hu (y : Rn 4) : coordBar 0 1 y = conj (xi y) := rfl
  have hv (y : Rn 4) : coordBar 2 3 y = conj (eta y) := rfl
  simp only [hu, hv, h₁, h₂, map_mul]
  ring

private lemma swing_deriv (x X : Rn 4) (s t : ℝ) :
    DifferentiableAt ℝ (fun y => swing y s t) x ∧
    fderiv ℝ (fun y => swing y s t) x X =
      fderiv ℝ oscFactor x X * (xi x * t - eta x * s) ^ 2 +
      2 * oscFactor x * (xi x * t - eta x * s) * (xi X * t - eta X * s) := by
  have e₁ := (coordMap 0 1).hasFDerivAt (x := x)
  have e₂ := (coordMap 2 3).hasFDerivAt (x := x)
  have h := (factor_deriv x X).1.hasFDerivAt.mul
    (((e₁.mul_const (t : ℂ)).sub (e₂.mul_const (s : ℂ))).pow 2)
  have hd : DifferentiableAt ℝ (fun y => swing y s t) x := h.differentiableAt
  refine ⟨hd, ?_⟩
  have he := DFunLike.congr_fun (hd.hasFDerivAt.unique h) X
  norm_num [nsmul_eq_mul] at he
  rw [he]
  have hu (y : Rn 4) : coordMap 0 1 y = xi y := rfl
  have hv (y : Rn 4) : coordMap 2 3 y = eta y := rfl
  simp only [hu, hv]
  ring

/-- The oscillatory form is differentiable in the ambient coordinates. -/
theorem swing_diff (x : Rn 4) (s t : ℝ) :
    DifferentiableAt ℝ (fun y => swing y s t) x :=
  (swing_deriv x 0 s t).1

private lemma deriv_determinant_eq_zero (u v a b g k : ℂ) (hg : g ≠ 0)
    (h₀ : k * u ^ 2 + 2 * g * u * a = 0) (h₁ : k * v ^ 2 + 2 * g * v * b = 0)
    (h₂ : k * (u - v) ^ 2 + 2 * g * (u - v) * (a - b) = 0) :
    u * b - v * a = 0 := by
  have hc : k * u * v + g * (u * b + v * a) = 0 := by
    linear_combination h₀ / 2 + h₁ / 2 - h₂ / 2
  have ht : g * (u * b - v * a) ^ 2 = 0 := by
    linear_combination (u * b + v * a) * hc - v * b * h₀ - u * a * h₁
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left hg)

private lemma scalar_deriv_zero (c : ℂ) (hc : 4 * conj c + 2 * c = 0) : c = 0 := by
  have hb := congrArg (conj : ℂ → ℂ) hc
  simp only [map_add, map_mul, map_ofNat, starRingEnd_self_apply, map_zero] at hb
  linear_combination hb / 3 - hc / 6

/-- The polynomial oscillatory form has injective ambient derivative at unit
lifts off the exceptional fibers. This includes every tangent direction. -/
theorem swing_deriv_imp (x X : Rn 4) (hx : ‖x‖ = 1) (hn : oscFactor x ≠ 0)
    (hs : ∀ s t : ℝ, fderiv ℝ (fun y => swing y s t) x X = 0) : X = 0 := by
  have hz (s t : ℝ) :
      fderiv ℝ oscFactor x X * (xi x * t - eta x * s) ^ 2 +
        2 * oscFactor x * (xi x * t - eta x * s) * (xi X * t - eta X * s) = 0 :=
    (swing_deriv x X s t).2.symm.trans (hs s t)
  have hd : xi x * eta X - eta x * xi X = 0 := by
    apply deriv_determinant_eq_zero _ _ _ _ (oscFactor x) (fderiv ℝ oscFactor x X) hn
    · simpa only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one, sub_zero]
        using hz 0 1
    · simpa only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one, zero_sub, neg_sq,
        mul_neg, neg_mul, neg_neg] using hz 1 0
    · simpa only [Complex.ofReal_one, mul_one] using hz 1 1
  obtain ⟨c, h₁, h₂⟩ := proportional x X hx hd
  obtain ⟨s, t, hst⟩ := nonzero_swing x hx hn
  have hzero : (4 * conj c + 2 * c) * swing x s t = 0 := by
    have he := hz s t
    rw [(factor_deriv x X).2 c h₁ h₂, h₁, h₂] at he
    unfold swing
    linear_combination he
  have hc := scalar_deriv_zero c ((mul_eq_zero.mp hzero).resolve_right hst)
  apply lift_ext
  · rw [h₁, hc, zero_mul]
    rfl
  · rw [h₂, hc, zero_mul]
    rfl

end FourDimensions.Internal
end
end
