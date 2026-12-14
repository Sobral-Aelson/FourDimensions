module

public import FourDimensions.Internal.Stage.PrincipalPerturbation
import FourDimensions.Internal.Stage.InteriorCutoffJet
import FourDimensions.Internal.Stage.HessianInterpolation

/-! # The first-order error in a localized shifted equation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {n : ℕ} {U : Set (Rn n)}
  {L : Rn n → HessOp n} {d : Rn n → (Rn n →L[ℝ] ℝ) →L[ℝ] ℝ} {χ : Rn n → ℝ}

attribute [local instance] hessGroup hessSpace

private theorem cutoffError_add (y : Rn n) (u v : ℝ) (p q : Rn n →L[ℝ] ℝ) :
    cutoffError χ y (u + v) (p + q) = cutoffError χ y u p + cutoffError χ y v q := by
  ext a b
  simp only [cutoffError, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, mul_add, add_mul]
  abel

private theorem cutoffError_smul (y : Rn n) (r u : ℝ) (p : Rn n →L[ℝ] ℝ) :
    cutoffError χ y (r • u) (r • p) = r • cutoffError χ y u p := by
  ext a b
  simp only [cutoffError, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]
  ring

private abbrev LowerJet (n : ℕ) := ℝ × (Rn n →L[ℝ] ℝ)

private def patchWeight (L : Rn n → HessOp n) (d : Rn n → (Rn n →L[ℝ] ℝ) →L[ℝ] ℝ)
    (χ : Rn n → ℝ) (y : Rn n) : LowerJet n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => -L y (cutoffError χ y p.1 p.2) - d y (χ y • p.2 + p.1 • fderiv ℝ χ y)
    map_add' := by
      intro p q
      simp only [Prod.fst_add, Prod.snd_add, cutoffError_add, map_add, smul_add, add_smul]
      abel
    map_smul' := by
      intro r p
      simp only [Prod.smul_fst, Prod.smul_snd, cutoffError_smul]
      simp only [map_smul, map_add,
        RingHom.id_apply, smul_smul, smul_eq_mul]
      ring }

private theorem patchWeight_apply (y : Rn n) (p : LowerJet n) :
    patchWeight L d χ y p =
      -L y (cutoffError χ y p.1 p.2) - d y (χ y • p.2 + p.1 • fderiv ℝ χ y) := rfl

private theorem patchWeight_zero {y : Rn n} (hy : y ∉ tsupport χ) :
    patchWeight L d χ y = 0 := by
  have h := notMem_tsupport_iff_eventuallyEq.mp hy
  have he₀ : χ y = 0 := h.eq_of_nhds
  have he₁ : fderiv ℝ χ y = 0 := by
    rw [h.fderiv_eq, show fderiv ℝ (0 : Rn n → ℝ) = 0 from fderiv_const 0]
    rfl
  have he₂ : fderiv ℝ (fderiv ℝ χ) y = 0 := by
    rw [h.fderiv.fderiv_eq, show fderiv ℝ (0 : Rn n → ℝ) = 0 from fderiv_const 0,
      show fderiv ℝ (0 : Rn n → Rn n →L[ℝ] ℝ) = 0 from fderiv_const 0]
    rfl
  apply ContinuousLinearMap.ext
  intro p
  have ha : cutoffError χ y p.1 p.2 = 0 := by
    ext u v
    simp only [cutoffError, he₁, he₂, add_apply, ContinuousLinearMap.smulRight_apply,
      zero_apply, zero_smul, smul_zero, add_zero]
  rw [patchWeight_apply, ha, he₀, he₁, zero_smul, smul_zero, add_zero, map_zero, map_zero,
    neg_zero, sub_zero, zero_apply]

private theorem smooth_constant_scale {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Rn n → V} (hg : ContDiff ℝ 1 g) (c : ℝ) :
    ContDiff ℝ 1 (fun x => c • g x) :=
  contDiff_const.smul hg

private theorem cutoffError_smooth_fixed (hχ : ContDiff ℝ ∞ χ) (p : LowerJet n) :
    ContDiff ℝ 1 (fun y => cutoffError χ y p.1 p.2) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  have he : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ χ)) := hd.fderiv_right (by simp)
  have hg : ContDiff ℝ 1 (fderiv ℝ χ) := hd.of_le (by simp)
  have hp : ContDiff ℝ 1 (fun _ : Rn n => p.2) := contDiff_const
  exact (hg.smulRight hp).add ((smooth_constant_scale he p.1).add (hp.smulRight hg))

private theorem patchWeight_smooth (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L U)
    (hd : ContDiffOn ℝ ∞ d U) (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ U) :
    ContDiff ℝ 1 (patchWeight L d χ) := by
  apply contDiff_clm_apply_iff.mpr
  intro p
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ tsupport χ
  · have h := hU.mem_nhds (hs hy)
    have hp : ContDiffAt ℝ 1 (fun z => χ z • p.2 + p.1 • fderiv ℝ χ z) y :=
      (((hχ.of_le (by simp)).contDiffAt).smul contDiffAt_const).add
        (smooth_constant_scale (hχ.fderiv_right (by simp)) p.1).contDiffAt
    have h₁ : ContDiffAt ℝ 1 L y := (hL.contDiffAt h).of_le (by simp)
    have h₂ : ContDiffAt ℝ 1 d y := (hd.contDiffAt h).of_le (by simp)
    exact (h₁.clm_apply (cutoffError_smooth_fixed hχ p).contDiffAt).neg.sub (h₂.clm_apply hp)
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz
    rw [patchWeight_zero (show z ∉ tsupport χ from hz)]
    rfl

private theorem lower_bound {κ M : ℝ} {f : Rn n → ℝ} {α : Ioo (0 : ℝ) 1}
    (hk : 1 ≤ κ) (hM : 0 ≤ M) (hf : ContDiff ℝ 2 f) (hb : ScaledJetBounds α κ M f) :
    let p := fun y => (f y, fderiv ℝ f y)
    let R := M * Real.sqrt (1 / κ)
    (∀ y, ‖p y‖ ≤ R) ∧ ∀ y z, ‖p y - p z‖ ≤ (R + R) * dist y z ^ α.val := by
  intro p R
  have hk' := zero_lt_one.trans_le hk
  have hr : 0 ≤ R := by unfold R; positivity
  have h : 1 / κ ≤ Real.sqrt (1 / κ) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hk').mpr hk)
  have h₀ (y) : ‖f y‖ ≤ R := by
    apply (hb.1 y).trans
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h hM
  refine ⟨fun y => ?_, fun y z => ?_⟩
  · rw [Prod.norm_def, max_le_iff]
    exact ⟨h₀ y, hb.2.1 y⟩
  rw [Prod.norm_def, max_le_iff]
  have he := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hr : R ≤ R + R)
    (Real.rpow_nonneg (dist_nonneg (x := y) (y := z)) α.val)
  refine ⟨?_, (hb.2.2.1 y z).trans he⟩
  change ‖f y - f z‖ ≤ _
  rcases le_total 1 (dist y z) with h | h
  · exact (norm_sub_le _ _).trans ((add_le_add (h₀ y) (h₀ z)).trans
      (le_mul_of_one_le_right (add_nonneg hr hr) (Real.one_le_rpow h α.property.1.le)))
  have h' : dist y z ≤ dist y z ^ α.val := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h α.property.1.le α.property.2.le
  have hmv := (convex_univ (𝕜 := ℝ) (E := Rn n)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hb.2.1 x) (mem_univ z) (mem_univ y)
  rw [← dist_eq_norm y z] at hmv
  exact hmv.trans ((mul_le_mul_of_nonneg_left h' hr).trans he)

private theorem weight_bound {X P : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [ProperSpace X] [NormedAddCommGroup P] [NormedSpace ℝ P]
    (α : Ioo (0 : ℝ) 1) (W : X → P →L[ℝ] ℝ)
    (hw : HasCompactSupport W) (hs : ContDiff ℝ 1 W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R → ∀ p : X → P, (∀ y, ‖p y‖ ≤ R) →
      (∀ y z, ‖p y - p z‖ ≤ (R + R) * dist y z ^ α.val) →
      (∀ y, ‖W y (p y)‖ ≤ C * R) ∧
      ∀ y z, ‖W y (p y) - W z (p z)‖ ≤ C * R * dist y z ^ α.val := by
  obtain ⟨K, hK, hb, hδ⟩ := compact_localPower_bound hw
    (fun y => localPower_of_smooth α (hs.contDiffAt (x := y)))
  refine ⟨3 * K, by positivity, ?_⟩
  intro R hr p hp hp'
  refine ⟨fun y => ?_, fun y z => ?_⟩
  · refine ((W y).le_opNorm (p y)).trans ?_
    refine (mul_le_mul (hb y) (hp y) (norm_nonneg (p y)) hK).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hr
  · refine (op_difference_bound (W y) (W z) (p y) (p z)).trans ?_
    have hd : 0 ≤ K * dist y z ^ α.val := by positivity
    refine (add_le_add (mul_le_mul (hb y) (hp' y z) (norm_nonneg (p y - p z)) hK)
      (mul_le_mul (hδ y z) (hp z) (norm_nonneg (p z)) hd)).trans_eq ?_
    ring

/-- Cutoff commutation cancels the Hessian of the trial field. Both
remaining terms factor through the same bounded functional of the
value and gradient. -/
private theorem patchWeight_identity (hχ : ContDiff ℝ ∞ χ) {f : Rn n → ℝ}
    (hf : ContDiff ℝ 2 f) (y : Rn n) :
    χ y * L y (fderiv ℝ (fderiv ℝ f) y) -
      L y (fderiv ℝ (fderiv ℝ (χ * f)) y) - d y (fderiv ℝ (χ * f) y) =
      patchWeight L d χ y (f y, fderiv ℝ f y) := by
  rw [cutoff_hessian ((hχ.of_le (by simp)).contDiffAt) hf.contDiffAt,
    fderiv_mul (hχ.differentiable (by simp) y) (hf.differentiable (by simp) y),
    map_add (L y), map_smul (L y), smul_eq_mul, patchWeight_apply]
  dsimp only
  abel

private theorem tsupport_patch {p : Rn n → LowerJet n} :
    tsupport (fun y => patchWeight L d χ y (p y)) ⊆ tsupport χ := by
  apply closure_minimal _ (isClosed_tsupport χ)
  intro y hy
  by_contra hn
  apply hy
  change patchWeight L d χ y (p y) = 0
  rw [patchWeight_zero hn]
  rfl

/-- One constant controls all shifts, data bounds and trial fields.
Only the coefficients on the open set containing the support of χ
are required to be smooth. -/
theorem patch_commutator (α : Ioo (0 : ℝ) 1)
    (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L U) (hd : ContDiffOn ℝ ∞ d U)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : ℝ, 1 ≤ κ → ∀ M : ℝ, 0 ≤ M → ∀ f : Rn n → ℝ,
      ContDiff ℝ 2 f → ScaledJetBounds α κ M f →
      let E := fun y => χ y * L y (fderiv ℝ (fderiv ℝ f) y) -
        L y (fderiv ℝ (fderiv ℝ (χ * f)) y) - d y (fderiv ℝ (χ * f) y)
      tsupport E ⊆ tsupport χ ∧
      (∀ y, ‖E y‖ ≤ C * M * Real.sqrt (1 / κ)) ∧
      ∀ y z, ‖E y - E z‖ ≤ C * M * Real.sqrt (1 / κ) * dist y z ^ α.val := by
  let W := patchWeight L d χ
  have hw : HasCompactSupport W := by
    apply hc.isCompact.of_isClosed_subset (isClosed_tsupport W)
    apply closure_minimal _ (isClosed_tsupport χ)
    intro y hy
    by_contra hn
    exact hy (patchWeight_zero hn)
  have hs' : ContDiff ℝ 1 W := patchWeight_smooth hU hL hd hχ hs
  obtain ⟨C, hC, h⟩ := weight_bound (X := Rn n) (P := LowerJet n) α W hw hs'
  refine ⟨C, hC, ?_⟩
  intro κ hk M hM f hf hjet E
  let p := fun y => (f y, fderiv ℝ f y)
  let R := M * Real.sqrt (1 / κ)
  have hr : 0 ≤ R := by unfold R; positivity
  have he : E = fun y => W y (p y) := funext (patchWeight_identity hχ hf)
  rw [he, mul_assoc C M]
  obtain ⟨hp, hp'⟩ := lower_bound hk hM hf hjet
  exact ⟨tsupport_patch, h R hr p hp hp'⟩

end FourDimensions.Internal
end
end
