module

public import FourDimensions.Internal.Stage.SegmentHolder

/-! # Higher local Hölder regularity -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff Interval

namespace FourDimensions.Internal

variable {E G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {x : E} {α : Ioo (0 : ℝ) 1} {k : ℕ}

/-- Local Cᵏ,α regularity with a two-point estimate at the last
derivative. Each derivative lives in the full operator norm. -/
def LocalClass (α : Ioo (0 : ℝ) 1) : ℕ → {Y : Type} → [NormedAddCommGroup Y] →
    [NormedSpace ℝ Y] → (E → Y) → E → Prop :=
  Nat.rec (motive := fun _ => {Y : Type} → [NormedAddCommGroup Y] →
    [NormedSpace ℝ Y] → (E → Y) → E → Prop)
    (fun {_} _ _ f y => LocalPower α f y)
    (fun _ ih {_} _ _ f y => ContDiffAt ℝ 1 f y ∧ ih (fderiv ℝ f) y)

namespace LocalClass

variable {f : E → G}

theorem zero : LocalClass α 0 f x ↔ LocalPower α f x := Iff.rfl

theorem succ : LocalClass α (k+1) f x ↔
    ContDiffAt ℝ 1 f x ∧ LocalClass α k (fderiv ℝ f) x := Iff.rfl

theorem two : LocalClass α 2 f x ↔
    ContDiffAt ℝ 2 f x ∧ LocalPower α (fderiv ℝ (fderiv ℝ f)) x := by
  rw [succ, succ, zero]
  constructor
  · rintro ⟨h,h',h''⟩
    have he := h.eventually (by simp)
    have hc : ContDiffAt ℝ ((↑(1 : ℕ) : ℕ∞ω) + 1) f x :=
      contDiffAt_succ_iff_hasFDerivAt.mpr ⟨fderiv ℝ f,⟨_,he,
        fun _ hy => (ContDiffAt.differentiableAt_one hy).hasFDerivAt⟩,by simpa using h'⟩
    exact ⟨hc,h''⟩
  · rintro ⟨h,h'⟩
    exact ⟨h.of_le (by norm_num),h.fderiv_right (by norm_num),h'⟩

theorem eventually (hf : LocalClass α k f x) : ∀ᶠ y in 𝓝 x, LocalClass α k f y := by
  induction k generalizing G with
  | zero =>
    simp only [zero] at hf ⊢
    exact hf.eventually
  | succ k ih =>
    rw [succ] at hf
    exact ((hf.1.eventually (by simp)).and (ih hf.2)).mono fun _ h => succ.mpr h

theorem lower (hf : LocalClass α (k+1) f x) : LocalClass α k f x := by
  induction k generalizing G with
  | zero => exact zero.mpr (localPower_of_smooth α (succ.mp hf).1)
  | succ k ih => exact succ.mpr ⟨(succ.mp hf).1,ih (succ.mp hf).2⟩

theorem congr (hf : LocalClass α k f x) {g : E → G} (h : f =ᶠ[𝓝 x] g) :
    LocalClass α k g x := by
  induction k generalizing G with
  | zero => exact zero.mpr ((zero.mp hf).congr h)
  | succ k ih =>
    rw [succ] at hf
    exact succ.mpr ⟨hf.1.congr_of_eventuallyEq h.symm, ih hf.2 h.fderiv⟩

theorem of_smooth (α : Ioo (0 : ℝ) 1) (k : ℕ) (hf : ContDiffAt ℝ ∞ f x) :
    LocalClass α k f x := by
  induction k generalizing G with
  | zero => exact zero.mpr (localPower_of_smooth α (hf.of_le (by simp)))
  | succ k ih => exact succ.mpr ⟨hf.of_le (by simp),ih (hf.fderiv_right (by simp))⟩

theorem post_linear (hf : LocalClass α k f x) (T : G →L[ℝ] H) :
    LocalClass α k (fun y => T (f y)) x := by
  induction k generalizing G H with
  | zero => exact zero.mpr ((zero.mp hf).postcomp T.contDiff.contDiffAt)
  | succ k ih =>
    rw [succ] at hf
    refine succ.mpr ⟨T.contDiff.contDiffAt.comp x hf.1,?_⟩
    apply (ih hf.2 (ContinuousLinearMap.compL ℝ E G H T)).congr
    filter_upwards [hf.1.eventually (by simp)] with y hy
    exact (T.hasFDerivAt.comp y hy.differentiableAt_one.hasFDerivAt).fderiv.symm

theorem prodMk {g : E → H} (hf : LocalClass α k f x) (hg : LocalClass α k g x) :
    LocalClass α k (fun y => (f y,g y)) x := by
  induction k generalizing G H with
  | zero => exact zero.mpr ((zero.mp hf).prodMk (zero.mp hg))
  | succ k ih =>
    rw [succ] at hf hg
    refine succ.mpr ⟨hf.1.prodMk hg.1,?_⟩
    let P : ((E →L[ℝ] G) × (E →L[ℝ] H)) →L[ℝ] E →L[ℝ] G × H :=
      (ContinuousLinearMap.prodL ℝ).toContinuousLinearMap
    apply ((ih hf.2 hg.2).post_linear P).congr
    filter_upwards [hf.1.eventually (by simp),hg.1.eventually (by simp)] with y hy hy'
    exact (hy.differentiableAt_one.hasFDerivAt.prodMk hy'.differentiableAt_one.hasFDerivAt).fderiv.symm

theorem contDiffAt (hf : LocalClass α k f x) : ContDiffAt ℝ k f x := by
  induction k generalizing G with
  | zero =>
    rw [Nat.cast_zero,contDiffAt_zero]
    have he := (zero.mp hf).eventually
    exact ⟨_,he, fun _ hy => (LocalPower.continuousAt hy).continuousWithinAt⟩
  | succ k ih =>
    rw [succ] at hf
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨fderiv ℝ f, ⟨_,hf.1.eventually (by simp),
      fun _ hy => (ContDiffAt.differentiableAt_one hy).hasFDerivAt⟩,ih hf.2⟩

theorem postcomp {g : G → H} (hf : LocalClass α k f x) (hg : ContDiffAt ℝ ∞ g (f x)) :
    LocalClass α k (g ∘ f) x := by
  induction k generalizing G H with
  | zero => exact zero.mpr ((zero.mp hf).postcomp (hg.of_le (by simp)))
  | succ k ih =>
    have h₀ := hf.lower
    rw [succ] at hf
    have h₁ := hg.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
    refine succ.mpr ⟨h₁.comp x hf.1,?_⟩
    have hD := ih h₀ (hg.fderiv_right (m := ∞) (by simp))
    let T := fun p : (G →L[ℝ] H) × (E →L[ℝ] G) => p.1.comp p.2
    have hT : ContDiff ℝ ∞ T := contDiff_fst.clm_comp contDiff_snd
    apply (ih (hD.prodMk hf.2) (g := T) hT.contDiffAt).congr
    filter_upwards [hf.1.eventually (by simp),
      hf.1.continuousAt.preimage_mem_nhds (h₁.eventually (by simp))] with y hy hy'
    exact (fderiv_comp y (ContDiffAt.differentiableAt_one hy') hy.differentiableAt_one).symm

theorem clm_apply {h : E → G →L[ℝ] H} (hh : LocalClass α k h x) (hf : LocalClass α k f x) :
    LocalClass α k (fun y => h y (f y)) x :=
  (hh.prodMk hf).postcomp (g := fun p : (G →L[ℝ] H) × G => p.1 p.2)
    (contDiffAt_fst.clm_apply contDiffAt_snd)

theorem add {g : E → G} (hf : LocalClass α k f x) (hg : LocalClass α k g x) :
    LocalClass α k (fun y => f y + g y) x :=
  (hf.prodMk hg).postcomp (g := fun p : G × G => p.1 + p.2) (contDiffAt_fst.add contDiffAt_snd)

theorem sub {g : E → G} (hf : LocalClass α k f x) (hg : LocalClass α k g x) :
    LocalClass α k (fun y => f y - g y) x :=
  (hf.prodMk hg).postcomp (g := fun p : G × G => p.1 - p.2) (contDiffAt_fst.sub contDiffAt_snd)

theorem smul {r : E → ℝ} (hr : LocalClass α k r x) (hf : LocalClass α k f x) :
    LocalClass α k (fun y => r y • f y) x :=
  (hr.prodMk hf).postcomp (g := fun p : ℝ × G => p.1 • p.2) (contDiffAt_fst.smul contDiffAt_snd)

theorem sum {ι : Type} (s : Finset ι) {g : ι → E → G}
    (h : ∀ i ∈ s, LocalClass α k (g i) x) :
    LocalClass α k (fun y => ∑ i ∈ s, g i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact of_smooth α k contDiffAt_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- In finite dimension, separate control on all fixed directions
reconstructs the entire continuous linear map by a finite basis sum. -/
theorem of_apply [FiniteDimensional ℝ G] {h : E → G →L[ℝ] H}
    (hh : ∀ v, LocalClass α k (fun y => h y v) x) : LocalClass α k h x := by
  let B := Module.finBasis ℝ G
  let T := fun i => ContinuousLinearMap.smulRightL ℝ G H
    (LinearMap.toContinuousLinearMap (B.coord i))
  have hsum : LocalClass α k (fun y => ∑ i, T i (h y (B i))) x := by
    apply sum
    intro i _
    exact (hh (B i)).post_linear (T i)
  apply hsum.congr
  filter_upwards with y
  ext v
  rw [sum_apply]
  exact (show ∑ i, B.repr v i • h y (B i) = h y v from by
    simpa only [map_sum,map_smul] using congrArg (h y) (B.sum_repr v))

theorem fderiv (hf : LocalClass α (k+1) f x) : LocalClass α k (_root_.fderiv ℝ f) x :=
  (succ.mp hf).2

theorem mono {j : ℕ} (hf : LocalClass α k f x) (h : j ≤ k) : LocalClass α j f x := by
  revert hf
  exact Nat.le_induction (P := fun m _ => LocalClass α m f x → LocalClass α j f x)
    id (fun _ _ ih h' => ih h'.lower) k h

theorem power (hf : LocalClass α k f x) : LocalPower α f x :=
  zero.mp (hf.mono (Nat.zero_le _))

theorem apply_fixed {h : E → G →L[ℝ] H} (hh : LocalClass α k h x) (v : G) :
    LocalClass α k (fun y => h y v) x :=
  hh.clm_apply (of_smooth α k contDiffAt_const)

end LocalClass

end FourDimensions.Internal
end
end
