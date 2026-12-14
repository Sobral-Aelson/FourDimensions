module

public import FourDimensions.Internal.Periodic.PhaseData
public import FourDimensions.Internal.Periodic.Expansion
public import FourDimensions.Internal.Viscosity.Matrix

/-! # The Hessian image of the periodic profile

On bounded phase representatives the Hessian is the restriction of a
smooth ambient map. A compact collection of such lifts represents the
entire image and gives a Lipschitz bound in the weighted product distance.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff

namespace FourDimensions.Internal

/-- Hessian at the given nonzero spatial point. -/
def periodicImage (a : Param) (ε : ℝ) (x : Punctured) : Sym :=
  hessMatrix (periodicV a ε) x.val

/-- Hessian at real phase t and oriented unit direction x. -/
def periodicLift (a : Param) (ε t : ℝ) (x : Sphere) : Sym :=
  hessMatrix (periodicV a ε) (periodicPoint ε t x)

theorem periodicImage_spec (a : Param) (ε : ℝ) (x : Punctured) :
    has_hessian (periodicV a ε) x.val (periodicImage a ε x) :=
  hessMatrix_spec ((periodicV_smooth a ε x.val x.property).of_le (by simp))

theorem periodicPoint_ne_zero (ε t : ℝ) (x : Sphere) : periodicPoint ε t x ≠ 0 :=
  smul_ne_zero (Real.exp_pos _).ne' (norm_ne_zero_iff.mp (x.property.trans_ne one_ne_zero))

theorem periodicLift_spec (a : Param) (ε t : ℝ) (x : Sphere) :
    has_hessian (periodicV a ε) (periodicPoint ε t x) (periodicLift a ε t x) :=
  hessMatrix_spec ((periodicV_smooth a ε _ (periodicPoint_ne_zero ε t x)).of_le (by simp))

theorem periodicLift_form (a : Param) (ε t : ℝ) (x : Sphere) (v : Rn 4) :
    form (periodicLift a ε t x) v v = phaseH a ε t x.val v :=
  ((periodicLift_spec a ε t x).2.2 v v).symm

/-- Joint smoothness of the lift in the phase and spatial variables. -/
theorem periodicLift_smooth (a : Param) {ε : ℝ} (he : 0 < ε) {t : ℝ} {x : Rn 4}
    (hx : x ≠ 0) : ContDiffAt ℝ ∞
      (fun z : ℝ × Rn 4 => hessMatrix (periodicV a ε) (Real.exp (z.1 / ε) • z.2)) (t, x) := by
  let p := fun z : ℝ × Rn 4 => Real.exp (z.1 / ε) • z.2
  have hp : ContDiff ℝ ∞ p :=
    ((contDiff_fst.div contDiff_const (fun _ => he.ne')).exp).smul contDiff_snd
  have hx' : p (t, x) ≠ 0 := smul_ne_zero (Real.exp_pos _).ne' hx
  have h : ContDiffAt ℝ (∞ + 2) (periodicV a ε) (p (t, x)) := by
    exact periodicV_smooth a ε _ hx'
  exact (hessMatrix_smooth (n := ∞) h).comp (t,x) hp.contDiffAt

/-- Equality of diagonal quadratic forms determines the symmetric matrix. -/
theorem sym_eq_of_form {M N : Sym} (h : ∀ v, form M v v = form N v v) : M = N := by
  have h₁ : psd (M - N) := fun v => by rw [form_sub, h, sub_self]
  have h₂ : psd (-(M - N)) := fun v => by rw [form_neg, form_sub, h, sub_self, neg_zero]
  have ht := tr_nonneg _ h₂
  rw [tr_neg] at ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ((psd_norm_le_trace _ h₁).trans (neg_nonneg.mp ht)))

/-- All choices of phase and projective representative give the same Hessian. -/
theorem periodicLift_eq (a : Param) {ε : ℝ} (he : 0 < ε) (t : ℝ) (x : Sphere)
    (y : Punctured) (ht : (t : Real.Angle) = (periodicArg ε y : Real.Angle))
    (hx : x.val = (periodicDir y).val ∨ x.val = -(periodicDir y).val) :
    periodicLift a ε t x = periodicImage a ε y := by
  have hrep : periodicImage a ε y = periodicLift a ε (periodicArg ε y) (periodicDir y) := by
    rw [periodicLift, periodic_rep he]
    rfl
  rw [hrep]
  apply sym_eq_of_form
  intro v
  have hx' : x.val ≠ 0 := norm_ne_zero_iff.mp (x.property.trans_ne one_ne_zero)
  have hy' : (periodicDir y).val ≠ 0 :=
    norm_ne_zero_iff.mp ((periodicDir y).property.trans_ne one_ne_zero)
  rw [periodicLift_form, periodicLift_form, phaseH_congr a he.ne' ht _ v hx']
  rcases hx with hx | hx
  · rw [hx]
  · rw [hx, phaseH_neg _ _ _ _ _ hy']

private def lifts : Set (ℝ × Rn 4) :=
  Icc (-(2 * Real.pi)) (2 * Real.pi) ×ˢ Metric.sphere (0 : Rn 4) 1

private theorem compact_lifts : IsCompact lifts := isCompact_Icc.prod (isCompact_sphere _ _)

private theorem mem_lifts {t : ℝ} (ht : |t| ≤ 2 * Real.pi) (x : Sphere) :
    (t, x.val) ∈ lifts :=
  ⟨abs_le.mp ht, by simp [x.property]⟩

private theorem lifts_ne_zero {z : ℝ × Rn 4} (hz : z ∈ lifts) : z.2 ≠ 0 := by
  have hn : ‖z.2‖ = 1 := by simpa using hz.2
  exact norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)

/-- All nonzero radii are covered by a compact family of phase lifts. -/
theorem periodicImage_compact (a : Param) {ε : ℝ} (he : 0 < ε) :
    IsCompact (range (periodicImage a ε)) := by
  let H := fun z : ℝ × Rn 4 => hessMatrix (periodicV a ε) (Real.exp (z.1 / ε) • z.2)
  have hc : ContinuousOn H lifts := fun z hz =>
    (periodicLift_smooth a he (t := z.1) (lifts_ne_zero hz)).continuousAt.continuousWithinAt
  have heq : range (periodicImage a ε) = Set.image H lifts := by
    ext M
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨t, _, ht, _, hb, _⟩ := phase_reps (periodicArg ε y) (periodicArg ε y)
      exact ⟨(t, (periodicDir y).val), mem_lifts hb _,
        periodicLift_eq a he t (periodicDir y) y ht (Or.inl rfl)⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨Real.exp (z.1 / ε) • z.2, smul_ne_zero (Real.exp_pos _).ne'
        (lifts_ne_zero hz)⟩, rfl⟩
  rw [heq]
  exact compact_lifts.image_of_continuousOn hc

private lemma weighted_bound {ε : ℝ} (he : 0 < ε) {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) :
    max s d ≤ (1 + ε) * (s / ε + d) := by
  have hs' := div_nonneg hs he.le
  have ht : s = ε * (s / ε) := (mul_div_cancel₀ _ he.ne').symm
  apply max_le
  · calc
      s = ε * (s / ε) := ht
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left zero_le_one)
        (le_add_of_nonneg_right hd) hs' (by positivity)
  · exact le_trans (le_add_of_nonneg_left hs') (le_mul_of_one_le_left
      (add_nonneg hs' hd) (le_add_of_nonneg_right he.le))

/-- At fixed positive frequency the Hessian is Lipschitz for the weighted
distance of phase and projective direction, uniformly over all radii. -/
theorem periodicImage_lip (a : Param) {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ x y : Punctured,
      ‖periodicImage a ε x - periodicImage a ε y‖ ≤ L * periodicDist ε x y := by
  let H := fun z : ℝ × Rn 4 => hessMatrix (periodicV a ε) (Real.exp (z.1 / ε) • z.2)
  have hl : LocallyLipschitzOn lifts H := by
    intro z hz
    have h : ContDiffAt ℝ 1 H z :=
      (periodicLift_smooth a he (t := z.1) (lifts_ne_zero hz)).of_le (by simp)
    obtain ⟨C, U, hU, hC⟩ := h.exists_lipschitzOnWith
    exact ⟨C, U, mem_nhdsWithin_of_mem_nhds hU, hC⟩
  obtain ⟨C, hC⟩ := hl.exists_lipschitzOnWith_of_compact compact_lifts
  refine ⟨((C : ℝ) + 1) * (1 + ε), by positivity, ?_⟩
  intro x y
  obtain ⟨t, s, ht, hs, htb, hsb, hts, _⟩ := phase_reps (periodicArg ε x) (periodicArg ε y)
  obtain ⟨z, hproj, hmin, hz⟩ := orient_pair (periodicDir x) (periodicDir y)
  have hd : ‖(periodicDir x).val - z.val‖ = projectiveDist (periodicDir x) (periodicDir y) :=
    (min_eq_left hmin).symm.trans hproj
  have h := hC.dist_le_mul _ (mem_lifts htb (periodicDir x)) _ (mem_lifts hsb z)
  rw [dist_eq_norm, Prod.dist_eq, Real.dist_eq, dist_eq_norm] at h
  change ‖periodicLift a ε t (periodicDir x) - periodicLift a ε s z‖ ≤
    C * max |t - s| ‖(periodicDir x).val - z.val‖ at h
  rw [periodicLift_eq a he _ _ x ht (Or.inl rfl), periodicLift_eq a he _ _ y hs hz] at h
  rw [periodicDist, ← hts, ← hd, mul_assoc]
  exact h.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (weighted_bound he (abs_nonneg _) (norm_nonneg _))
    (le_max_of_le_left (abs_nonneg _)) (by positivity))

end FourDimensions.Internal

end
end
