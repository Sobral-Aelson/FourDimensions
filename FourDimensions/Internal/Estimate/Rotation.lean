module

public import FourDimensions.Internal.Geometry.Hopf
public import FourDimensions.Statements.LogProfile
public import FourDimensions.Statements.RotatedLog

/-! # Moving an exceptional fiber to the chart of §4.1

A square root of the planar Hopf coordinate gives the half-angle rotation.
The sign d selects the identity or the transformation (ξ, η) ↦ (conj ξ, −conj η)
after the rotation. This keeps B fixed and selects the positive mixed product.
-/

public section
noncomputable section
set_option autoImplicit false
namespace FourDimensions.Internal

private def mix (c s d : ℝ) (v : Rn 4) : Rn 4 :=
  !₂[c * v 0 + s * v 2, d * (c * v 1 + s * v 3),
    d * (c * v 2 - s * v 0), c * v 3 - s * v 1]

private lemma mix_norm (c s d : ℝ) (hc : c ^ 2 + s ^ 2 = 1) (hd : d ^ 2 = 1)
    (v : Rn 4) : ‖mix c s d v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
  change (c * v 0 + s * v 2) ^ 2 + (d * (c * v 1 + s * v 3)) ^ 2 +
      (d * (c * v 2 - s * v 0)) ^ 2 + (c * v 3 - s * v 1) ^ 2 = _
  rw [mul_pow d, mul_pow d, hd]
  linear_combination (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) * hc

private def mixIsometry (c s d : ℝ) (hc : c ^ 2 + s ^ 2 = 1) (hd : d ^ 2 = 1) :
    Rn 4 →ₗᵢ[ℝ] Rn 4 where
  toFun := mix c s d
  map_add' := by
    intro v u
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [mix] <;> ring
  map_smul' := by
    intro r v
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [mix] <;> ring
  norm_map' := mix_norm _ _ _ hc hd

private lemma mix_quad (c s d : ℝ) (hc : c ^ 2 + s ^ 2 = 1) (hd : d ^ 2 = 1)
    (v : Rn 4) :
    Y1 (mix c s d v) = (c ^ 2 - s ^ 2) * Y1 v + (2 * c * s) * Y2 v ∧
    Y2 (mix c s d v) = d * ((c ^ 2 - s ^ 2) * Y2 v - (2 * c * s) * Y1 v) ∧
    B (mix c s d v) = B v := by
  have hξ : xi (mix c s d v) = ⟨c * v 0 + s * v 2, d * (c * v 1 + s * v 3)⟩ := rfl
  have hη : eta (mix c s d v) = ⟨d * (c * v 2 - s * v 0), c * v 3 - s * v 1⟩ := rfl
  unfold Y1 Y2 B
  rw [hξ, hη]
  simp only [xi, eta, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  refine ⟨?_, ?_, ?_⟩
  · rw [← sq (d * _), ← sq (d * _), mul_pow d, mul_pow d, hd]
    ring
  · ring
  · linear_combination 2 * (v 0 * v 3 - v 1 * v 2) * hc -
      2 * (c * v 1 + s * v 3) * (c * v 2 - s * v 0) * hd

private lemma half_angle (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ c ^ 2 - s ^ 2 = a ∧ 2 * c * s = b := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (⟨a, b⟩ : ℂ) (by decide : 0 < 2)
  have hr := congrArg Complex.re hz
  have hi := congrArg Complex.im hz
  simp only [sq, Complex.mul_re, Complex.mul_im] at hr hi
  have ha : z.re ^ 2 - z.im ^ 2 = a := by rw [sq, sq, hr]
  have hb : 2 * z.re * z.im = b := by linarith only [hi]
  refine ⟨z.re, z.im, ?_, ha, hb⟩
  rw [← sq_eq_sq₀ (by positivity) zero_le_one]
  rw [← ha, ← hb] at h
  linarith only [h]

private lemma rotate_diagonal (a b : ℝ) (hn : a ^ 2 + b ^ 2 = 1) (he : a ^ 2 = b ^ 2) :
    ∃ T : Rn 4 ≃ₗᵢ[ℝ] Rn 4, (∀ v, Y1 (T v) = a * Y1 v + b * Y2 v) ∧
      (∀ v, B (T v) = B v) ∧ ∀ v, 2 * Y1 (T v) * Y2 (T v) = Y1 v ^ 2 - Y2 v ^ 2 := by
  obtain ⟨c, s, hc, ha, hb⟩ := half_angle a b hn
  let d := -2 * a * b
  have hd : d ^ 2 = 1 := by
    calc
      d ^ 2 = (a ^ 2 + b ^ 2) ^ 2 - (a ^ 2 - b ^ 2) ^ 2 := by dsimp only [d]; ring
      _ = 1 := by rw [hn, he, sub_self]; norm_num
  let U := mixIsometry c s d hc hd
  have hu : Function.Surjective U := LinearMap.surjective_of_injective
    (f := U.toLinearMap) U.injective
  let T := LinearIsometryEquiv.ofSurjective U hu
  have ht (v : Rn 4) : Y1 (T v) = a * Y1 v + b * Y2 v ∧
      Y2 (T v) = d * (a * Y2 v - b * Y1 v) ∧ B (T v) = B v := by
    rw [← ha, ← hb]
    exact mix_quad c s d hc hd v
  refine ⟨T, fun v => (ht v).1, fun v => (ht v).2.2, ?_⟩
  intro v
  rw [(ht v).1, (ht v).2.1]
  calc
    _ = 2 * d * (a ^ 2 - b ^ 2) * Y1 v * Y2 v +
        d ^ 2 * (Y1 v ^ 2 - Y2 v ^ 2) := by dsimp only [d]; ring
    _ = _ := by rw [he, sub_self, hd]; ring

private lemma log_profile_rotated (T : Rn 4 ≃ₗᵢ[ℝ] Rn 4) (hB : ∀ v, B (T v) = B v)
    (hP : ∀ v, 2 * Y1 (T v) * Y2 (T v) = Y1 v ^ 2 - Y2 v ^ 2) (a : Param) (v : Rn 4) :
    logProfile a v = rotatedLog a (T v) := by
  by_cases hv : v = 0
  · rw [hv, map_zero, logProfile, rotatedLog, dite_eq_left rfl, dite_eq_left rfl]
  have ht : T v ≠ 0 := mt T.map_eq_zero_iff.mp hv
  have hp : rotatedP ⟨T v, ht⟩ = P (hopf ⟨v, hv⟩) := by
    change 2 * (Y1 (T v) / ‖T v‖ ^ 2) * (Y2 (T v) / ‖T v‖ ^ 2) =
      (Y1 v / ‖v‖ ^ 2) ^ 2 - (Y2 v / ‖v‖ ^ 2) ^ 2
    rw [T.norm_map, div_pow, div_pow, ← sub_div, ← hP]
    ring
  have hz : z ⟨T v, ht⟩ = z ⟨v, hv⟩ := by
    change B (T v) / ‖T v‖ ^ 2 = B v / ‖v‖ ^ 2
    rw [hB, T.norm_map]
  rw [logProfile, rotatedLog, dite_eq_right hv, dite_eq_right ht, phi, G]
  dsimp only
  rw [hp, hz, hB, T.norm_map]

private lemma eta_vanishes (v : Rn 4) (hv : ‖v‖ = 1) (h₁ : Y1 v = 1) : eta v = 0 := by
  have h := pair_norm_sq v
  rw [hv] at h
  rw [Y1] at h₁
  rw [← norm_eq_zero, ← sq_eq_zero_iff]
  linarith only [h, h₁]

/-- One isometry moves the entire common exceptional fiber to η = 0. It preserves
the null form and carries the original solution to the plus-sign chart for every a. -/
theorem exception_rotation (x y : Sphere) (he : same_exception x y) :
    ∃ T : Rn 4 ≃ₗᵢ[ℝ] Rn 4, eta (T x.val) = 0 ∧ eta (T y.val) = 0 ∧
      (∀ v, B (T v) = B v) ∧ ∀ (a : Param) v, logProfile a v = rotatedLog a (T v) := by
  obtain ⟨hx, _, hxy⟩ := he
  rw [G] at hx
  have hz : z (unitPoint x) = 0 := by
    rw [← sq_eq_zero_iff]
    linarith only [hx, sq_nonneg (P (hopf (unitPoint x))), sq_nonneg (z (unitPoint x))]
  rw [hz, sq (0 : ℝ), zero_mul, mul_zero, add_zero, sq_eq_zero_iff, ← planar_eq_hopf] at hx
  have hdiag : Y1 x.val ^ 2 = Y2 x.val ^ 2 := sub_eq_zero.mp hx
  have hn := hopf_unit (unitPoint x)
  rw [hz, ← planar_eq_hopf, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    sq (0 : ℝ), zero_mul, add_zero] at hn
  have hunit : Y1 x.val ^ 2 + Y2 x.val ^ 2 = 1 := hn
  obtain ⟨T, h₁, hB, hP⟩ := rotate_diagonal _ _ hunit hdiag
  rw [← planar_eq_hopf, ← planar_eq_hopf] at hxy
  have hy₁ : Y1 x.val = Y1 y.val := congrArg (fun u : Rn 2 => u 0) hxy
  have hy₂ : Y2 x.val = Y2 y.val := congrArg (fun u : Rn 2 => u 1) hxy
  refine ⟨T, ?_, ?_, hB, log_profile_rotated T hB hP⟩
  · apply eta_vanishes _ ((T.norm_map _).trans x.property)
    rw [h₁, ← sq, ← sq, hunit]
  · apply eta_vanishes _ ((T.norm_map _).trans y.property)
    rw [h₁, ← hy₁, ← hy₂, ← sq, ← sq, hunit]

end FourDimensions.Internal
end
end
