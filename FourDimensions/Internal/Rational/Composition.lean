module

public import FourDimensions.Internal.Rational.Stereo
public import FourDimensions.Internal.Rational.Algebra
public import FourDimensions.Internal.Operator.Support

/-! # Polynomial perturbations in stereographic coordinates

The ambient linear coordinates can be chosen in any basis. Each coordinate
after stereographic substitution has the positive denominator 1 + ‖Y‖².
The trace correction and the projection give the prescribed translations.
-/

public section
noncomputable section
set_option autoImplicit false
namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ι : Type*}

/-- Every linear coordinate of the inverse stereographic image of a linear
map from Sym is rational in the original sixteen matrix coordinates. -/
theorem rational_stereo_linear (A : Sym →L[ℝ] E) (l : WithLp 2 (E × ℝ) →L[ℝ] ℝ) :
    rational_no_poles (fun M => l (stereo (A M))) := by
  let K := l.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap
  let u := K.comp (ContinuousLinearMap.inl ℝ E ℝ)
  have split (y : E) (r s : ℝ) :
      l (WithLp.toLp 2 (r • y, s)) = r * u y + s * K (0,1) := by
    change K (r • y, s) = _
    rw [show (r • y, s) = r • (y, (0 : ℝ)) + s • ((0 : E), (1 : ℝ)) by simp,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rfl
  have hn := rational_norm_sq A
  have hd := rational_add (rational_const 1) hn
  have hpos (M : Sym) : 1 + ‖A M‖ ^ 2 ≠ 0 := by positivity
  simp only [stereo, split]
  exact rational_add
    (rational_mul (rational_div (rational_const 2) hd hpos) (rational_linear (u.comp A)))
    (rational_mul (rational_div (rational_sub hn (rational_const 1)) hd hpos)
      (rational_const (K (0,1))))

/-- Polynomial evaluation after a linear image and inverse stereographic projection. -/
theorem rational_stereo_eval (A : Sym →L[ℝ] E) (l : ι → WithLp 2 (E × ℝ) →L[ℝ] ℝ)
    (p : MvPolynomial ι ℝ) :
    rational_no_poles (fun M => MvPolynomial.eval (fun i => l i (stereo (A M))) p) :=
  rational_eval p (fun i => rational_stereo_linear A (l i))

/-- The trace summand in the representation of the uniformly elliptic operator. -/
theorem rational_quarter_trace : rational_no_poles (fun M => tr M / 4) := by
  have ht : rational_no_poles tr := rational_linear trCLM
  exact rational_div ht (rational_const 4) (by norm_num)

/-- The proposed operator in Proposition 6.1 has no real poles for every
ambient polynomial defining the perturbation. -/
theorem rational_stereo_operator (W : Submodule ℝ Sym)
    (l : ι → WithLp 2 (↥(normalSpace W) × ℝ) →L[ℝ] ℝ) (p : MvPolynomial ι ℝ) :
    rational_no_poles (fun M => tr M / 4 +
      MvPolynomial.eval (fun i => l i (stereo (project W M))) p) :=
  rational_add rational_quarter_trace
    (@rational_stereo_eval ↥(normalSpace W) inferInstance inferInstance inferInstance ι
      (project W) l p)

/-- Vanishing at the marked point σ(0) gives the exact normalization at zero. -/
theorem stereo_operator_zero (W : Submodule ℝ Sym)
    (q : WithLp 2 (↥(normalSpace W) × ℝ) → ℝ) (hq : q (stereo 0) = 0) :
    tr 0 / 4 + q (stereo (project W 0)) = 0 := by
  rw [tr_zero, map_zero, hq, zero_div, add_zero]

/-- Every translated value agrees with the original one because the trace
and projection both annihilate W. -/
theorem stereo_operator_translate (W : Submodule ℝ Sym) (hw : ∀ Z ∈ W, tr Z = 0)
    (q : WithLp 2 (↥(normalSpace W) × ℝ) → ℝ) (M Z : Sym) (hz : Z ∈ W) :
    tr (M + Z) / 4 + q (stereo (project W (M + Z))) =
      tr M / 4 + q (stereo (project W M)) := by
  rw [tr_add, hw Z hz, add_zero, map_add, project_kill W Z hz, add_zero]

end FourDimensions.Internal
end
end
