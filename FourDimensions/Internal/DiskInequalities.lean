module

public import FourDimensions.Statements.DiskMap

/-! # The disk inequalities in sum and difference coordinates

In the coordinates (x₀+x₁, x₀−x₁), the squared norm doubles and P is the
product. This keeps the change of orthonormal basis in §3.2 free of radicals.
The two linear forms are interchanged on the output to account for J.
-/

public section
noncomputable section
set_option autoImplicit false

namespace FourDimensions.Internal

private def plusCoord (h : Rn 2) : ℝ := h 0 + h 1
private def minusCoord (h : Rn 2) : ℝ := h 0 - h 1

private lemma coord_norm (h : Rn 2) :
    plusCoord h ^ 2 + minusCoord h ^ 2 = 2 * ‖h‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  unfold plusCoord minusCoord
  ring

private lemma coord_poly (h : Rn 2) : P h = plusCoord h * minusCoord h := by
  unfold P plusCoord minusCoord
  ring

private lemma coord_map (h : Rn 2) :
    minusCoord (diskMap h) = plusCoord h * (1 + minusCoord h ^ 2 / 2) ∧
    plusCoord (diskMap h) = minusCoord h * (1 + plusCoord h ^ 2 / 2) := by
  rw [diskMap, coord_poly]
  constructor <;> simp [plusCoord, minusCoord] <;> ring

private lemma coord_ne (d : Rn 2) (hd : d ≠ 0) :
    plusCoord d ≠ 0 ∨ minusCoord d ≠ 0 := by
  by_contra! he
  have hs := coord_norm d
  rw [he.1, he.2] at hs
  linarith only [hs, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd)]

private lemma coord_lt {a : ℝ} {b : Rn 2}
    (lt : 2 * a ^ 2 < minusCoord b ^ 2 + plusCoord b ^ 2) : |a| < ‖b‖ := by
  rw [← sq_lt_sq₀ (abs_nonneg a) (norm_nonneg b), sq_abs]
  linarith only [coord_norm b, lt]

private lemma coord_open (h : Rn 2) (hh : ‖h‖ ≤ 1) (reg : ‖h‖ < 1 ∨ P h ≠ 0) :
    plusCoord h ^ 2 < 2 ∧ minusCoord h ^ 2 < 2 := by
  have hn := coord_norm h
  rcases reg with hi | hp
  · have hlt := (sq_lt_sq₀ (norm_nonneg _) zero_le_one).2 hi
    constructor
    · linarith only [hn, hlt, sq_nonneg (minusCoord h)]
    · linarith only [hn, hlt, sq_nonneg (plusCoord h)]
  · rw [coord_poly, mul_ne_zero_iff] at hp
    have hle := (sq_le_sq₀ (norm_nonneg _) zero_le_one).2 hh
    constructor
    · linarith only [hn, hle, sq_pos_of_ne_zero hp.2]
    · linarith only [hn, hle, sq_pos_of_ne_zero hp.1]

private lemma plus_sub (h k : Rn 2) : plusCoord (h - k) = plusCoord h - plusCoord k := by
  simp [plusCoord]
  ring

private lemma minus_sub (h k : Rn 2) : minusCoord (h - k) = minusCoord h - minusCoord k := by
  simp [minusCoord]
  ring

private lemma coord_mid (h k : Rn 2) (hh : ‖h‖ ≤ 1) (hk : ‖k‖ ≤ 1) (hne : h ≠ k) :
    ((plusCoord h + plusCoord k) / 2) ^ 2 < 2 ∧
    ((minusCoord h + minusCoord k) / 2) ^ 2 < 2 := by
  have h₁ := (sq_le_sq₀ (norm_nonneg _) zero_le_one).2 hh
  have h₂ := (sq_le_sq₀ (norm_nonneg _) zero_le_one).2 hk
  have hd := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  have hb := coord_norm (h - k)
  rw [plus_sub, minus_sub] at hb
  have hsum : ((plusCoord h + plusCoord k) / 2) ^ 2 +
      ((minusCoord h + minusCoord k) / 2) ^ 2 < 2 := by
    linarith only [h₁, h₂, hd, hb, coord_norm h, coord_norm k]
  constructor
  · linarith only [hsum, sq_nonneg ((minusCoord h + minusCoord k) / 2)]
  · linarith only [hsum, sq_nonneg ((plusCoord h + plusCoord k) / 2)]

/-- Disk estimate with the paper's orthonormal coordinates multiplied by √2. -/
private lemma disk_strict (u v s t q r : ℝ) (hd : s ≠ 0 ∨ t ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hq' : 2 ≤ 2 * q + v ^ 2) (hr' : 2 ≤ 2 * r + u ^ 2) :
    2 * (v * s + u * t) ^ 2 <
      (q * s + v * (v * s + u * t)) ^ 2 + (r * t + u * (v * s + u * t)) ^ 2 := by
  by_cases hD : v * s + u * t = 0
  · simp only [hD, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    rcases hd with hs | ht
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero hq.ne' hs)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero hr.ne' ht))
  -- Write z = Q⁻¹w = (a, b).
  let a := v / q
  let b := u / r
  have ha : q * a = v := mul_div_cancel₀ _ hq.ne'
  have hb : r * b = u := mul_div_cancel₀ _ hr.ne'
  have hz : 2 * (a ^ 2 + b ^ 2) < (1 + (v * a + u * b)) ^ 2 := by
    have hqa : q * a ^ 2 = v * a := by rw [sq, ← mul_assoc, ha]
    have hrb : r * b ^ 2 = u * b := by rw [sq, ← mul_assoc, hb]
    have hva : 0 ≤ v * a := hqa ▸ mul_nonneg hq.le (sq_nonneg a)
    have hub : 0 ≤ u * b := hrb ▸ mul_nonneg hr.le (sq_nonneg b)
    linarith only [mul_le_mul_of_nonneg_right hq' (sq_nonneg a),
      mul_le_mul_of_nonneg_right hr' (sq_nonneg b), hqa, hrb, mul_nonneg hva hub]
  let D := v * s + u * t
  let x := q * s + v * D
  let y := r * t + u * D
  have hdot : a * x + b * y = (1 + (v * a + u * b)) * D := by
    dsimp only [x, y]
    rw [mul_add a, mul_add b, ← mul_assoc a q, ← mul_assoc b r, mul_comm a q, mul_comm b r,
      ha, hb]
    dsimp only [D]
    ring
  refine lt_of_mul_lt_mul_left ?_ (add_nonneg (sq_nonneg a) (sq_nonneg b))
  calc
    (a ^ 2 + b ^ 2) * (2 * D ^ 2) = 2 * (a ^ 2 + b ^ 2) * D ^ 2 := by ring
    _ < (1 + (v * a + u * b)) ^ 2 * D ^ 2 := mul_lt_mul_of_pos_right hz (sq_pos_of_ne_zero hD)
    _ = (a * x + b * y) ^ 2 := by rw [hdot, mul_pow]
    _ ≤ (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by
      rw [add_comm (x ^ 2), sq_add_sq_mul_sq_add_sq]
      exact le_add_of_nonneg_left (sq_nonneg _)

private lemma disk_derivatives (h d : Rn 2) :
    fderiv ℝ P h d = 2 * h 0 * d 0 - 2 * h 1 * d 1 ∧
    (fderiv ℝ diskMap h d) 0 = d 0 + (fderiv ℝ P h d / 2) * h 0 + (P h / 2) * d 0 ∧
    (fderiv ℝ diskMap h d) 1 = -d 1 + (fderiv ℝ P h d / 2) * h 1 + (P h / 2) * d 1 := by
  have e₀ := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 h 0
  have e₁ := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 h 1
  have hP := (e₀.pow 2).sub (e₁.pow 2)
  have hPd : DifferentiableAt ℝ P h := hP.differentiableAt
  have half : HasFDerivAt (fun v => P v / 2) ((2 : ℝ)⁻¹ • fderiv ℝ P h) h := by
    simp_rw [div_eq_mul_inv]
    exact hPd.hasFDerivAt.mul_const _
  have db₀ := e₀.add (half.mul e₀)
  have db₁ := e₁.neg.add (half.mul e₁)
  have hb : DifferentiableAt ℝ diskMap h := by
    apply differentiableAt_euclidean.mpr
    intro i
    fin_cases i
    · exact db₀.differentiableAt
    · exact db₁.differentiableAt
  have proj (i : Fin 2) :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (diskMap h) i).comp h hb.hasFDerivAt
  refine ⟨?_, ?_, ?_⟩
  · have eq := hPd.hasFDerivAt.unique hP
    rw [eq]
    norm_num [nsmul_eq_mul]
  · have eq := DFunLike.congr_fun ((proj 0).unique db₀) d
    change (fderiv ℝ diskMap h d) 0 =
      d 0 + (P h / 2 * d 0 + h 0 * (2⁻¹ * fderiv ℝ P h d)) at eq
    rw [eq]
    ring
  · have eq := DFunLike.congr_fun ((proj 1).unique db₁) d
    change (fderiv ℝ diskMap h d) 1 =
      -d 1 + (P h / 2 * d 1 + h 1 * (2⁻¹ * fderiv ℝ P h d)) at eq
    rw [eq]
    ring

/-- A common estimate. The two nonnegative corrections are zero for the differential. -/
private lemma disk_compare (u v s t m n : ℝ) (hu : u ^ 2 < 2) (hv : v ^ 2 < 2)
    (hd : s ≠ 0 ∨ t ≠ 0) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    2 * (v * s + u * t) ^ 2 <
      ((1 - v ^ 2 / 2 + m) * s + v * (v * s + u * t)) ^ 2 +
      ((1 - u ^ 2 / 2 + n) * t + u * (v * s + u * t)) ^ 2 :=
  disk_strict u v s t _ _ hd (by linarith only [hv, hm]) (by linarith only [hu, hn])
    (by linarith only [hm]) (by linarith only [hn])

private lemma disk_secant (h k : Rn 2) (hh : ‖h‖ ≤ 1) (hk : ‖k‖ ≤ 1) (hne : h ≠ k) :
    |P h - P k| < ‖diskMap h - diskMap k‖ := by
  let u := (plusCoord h + plusCoord k) / 2
  let v := (minusCoord h + minusCoord k) / 2
  let s := plusCoord h - plusCoord k
  let t := minusCoord h - minusCoord k
  obtain ⟨hu, hv⟩ := coord_mid h k hh hk hne
  have hd : s ≠ 0 ∨ t ≠ 0 := by
    simpa only [plus_sub, minus_sub] using coord_ne (h - k) (sub_ne_zero.mpr hne)
  have ep : P h - P k = v * s + u * t := by
    rw [coord_poly, coord_poly]
    dsimp only [v, s, u, t]
    ring
  have ex : minusCoord (diskMap h - diskMap k) =
      (1 - v ^ 2 / 2 + t ^ 2 / 8) * s + v * (v * s + u * t) := by
    rw [minus_sub, (coord_map h).1, (coord_map k).1]
    dsimp only [v, s, u, t]
    ring
  have ey : plusCoord (diskMap h - diskMap k) =
      (1 - u ^ 2 / 2 + s ^ 2 / 8) * t + u * (v * s + u * t) := by
    rw [plus_sub, (coord_map h).2, (coord_map k).2]
    dsimp only [v, s, u, t]
    ring
  apply coord_lt
  rw [ep, ex, ey]
  exact disk_compare u v s t _ _ hu hv hd (by positivity) (by positivity)

private lemma disk_tangent (h : Rn 2) (hh : ‖h‖ ≤ 1) (reg : ‖h‖ < 1 ∨ P h ≠ 0)
    (d : Rn 2) (hd : d ≠ 0) : |fderiv ℝ P h d| < ‖fderiv ℝ diskMap h d‖ := by
  obtain ⟨hu, hv⟩ := coord_open h hh reg
  obtain ⟨ep, e₀, e₁⟩ := disk_derivatives h d
  apply coord_lt
  refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq
    (disk_compare (plusCoord h) (minusCoord h) (plusCoord d) (minusCoord d)
      0 0 hu hv (coord_ne d hd) le_rfl le_rfl) ?_)
  · rw [ep]
    unfold plusCoord minusCoord
    ring
  · unfold plusCoord minusCoord
    rw [e₀, e₁, ep]
    unfold P
    ring

/-- Lemma 3.2. Strict two-point and differential bounds on the closed disk. -/
theorem disk_inequalities :
    (∀ h k : Rn 2, ‖h‖ ≤ 1 → ‖k‖ ≤ 1 → h ≠ k → |P h - P k| < ‖diskMap h - diskMap k‖) ∧
    (∀ h : Rn 2, ‖h‖ ≤ 1 → (‖h‖ < 1 ∨ P h ≠ 0) → ∀ d : Rn 2, d ≠ 0 →
      |fderiv ℝ P h d| < ‖fderiv ℝ diskMap h d‖) := by
  exact ⟨disk_secant, disk_tangent⟩

end FourDimensions.Internal
end
end
