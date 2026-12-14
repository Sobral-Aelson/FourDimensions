module

public import FourDimensions.Internal.Stage.ApproximateShift
import FourDimensions.Internal.Stage.SegmentHolder

/-! # Combining local solvers with a decaying residual -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff Manifold NNReal

namespace FourDimensions.Internal

universe u
variable {n : ℕ} {X : Type u} [MetricSpace X] [ChartedSpace (Rn n) X]
  [IsManifold 𝓘(ℝ, Rn n) ∞ X] {α : Ioo (0 : ℝ) 1}
  {F : Sym → ℝ} {H : Field2 n X → X → Sym} {h : Field2 n X}

attribute [local instance] arrayModule holderModule


/-- The shifted linearization with the zeroth coefficient removed. -/
def shiftAction (F : Sym → ℝ) (H : Field2 n X → X → Sym) (h : Field2 n X)
    (κ : ℝ) (f : Field2 n X) (x : X) : ℝ :=
  linearized F H h f x - f.val x * linearized F H h (fieldConst n X 1) x - κ * f.val x

theorem shiftAction_add (hc : ellipticCharts F H h) (κ : ℝ) (f g : Field2 n X) (x : X) :
    shiftAction F H h κ (fieldLine f g 1) x =
      shiftAction F H h κ f x + shiftAction F H h κ g x := by
  have he : (fieldLine f g 1).val x = f.val x + g.val x := by simp [fieldLine]
  unfold shiftAction linearized
  rw [hc.fieldLine_eq,one_smul,he,add_sub_right_comm,map_add]
  ring

theorem ChartHolder.add {f g : Field2 n X} (hf : ChartHolder α f) (hg : ChartHolder α g) :
    ChartHolder α (fieldLine f g 1) := by
  intro e he y hy
  have h (k : Field2 n X) : ContDiffAt ℝ 2 (k.val ∘ e.symm) y :=
    (k.property.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he))).contDiffOn
        |>.contDiffAt (e.open_target.mem_nhds hy)
  apply ((hf _ he _ hy).add (hg _ he _ hy)).congr
  filter_upwards [(h f).eventually (by simp),(h g).eventually (by simp)] with z hz hz'
  have hfg : (fieldLine f g 1).val ∘ e.symm = f.val ∘ e.symm + (1:ℝ) • (g.val ∘ e.symm) := rfl
  rw [hfg,(line_jet hz hz' 1).2,one_smul]

/-- Patchwise cancellation against a prescribed multiple of the data.
Only the error is measured in the ambient Hölder space. -/
def PatchSolver (α : Ioo (0 : ℝ) 1) (F : Sym → ℝ) (H : Field2 n X → X → Sym)
    (h : Field2 n X) (ψ : X → ℝ) : Prop :=
  ∃ C : ℝ, ∃ hC : 0 ≤ C, ∀ κ : ℝ, 1 ≤ κ →
    ∃ (R : HolderSpace α X ℝ → Field2 n X) (e : HolderSpace α X ℝ → X → ℝ),
      HolderError ⟨C * Real.sqrt (1 / κ),mul_nonneg hC (Real.sqrt_nonneg _)⟩ e ∧
      (∀ w, ChartHolder α (R w)) ∧
      ∀ w x, shiftAction F H h κ (R w) x = ψ x * holderEval α ℝ x w - e w x

private theorem combine_fields {ι : Type*} (hc : ellipticCharts F H h) (κ : ℝ)
    (f : ι → Field2 n X) (hf : ∀ i, ChartHolder α (f i)) (s : Finset ι) :
    ∃ g, ChartHolder α g ∧ ∀ x, shiftAction F H h κ g x = ∑ i ∈ s, shiftAction F H h κ (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fieldConst n X 0,?_,fun x => ?_⟩
    · intro e _ y _
      apply localPower_of_smooth
      have hz : (fieldConst n X 0).val ∘ e.symm = fun _ => (0 : ℝ) := rfl
      rw [hz]
      exact ((contDiff_const (𝕜 := ℝ) (n := (3 : ℕ∞ω)) (c := (0:ℝ)) (E := Rn n)).fderiv_right
        (m := 2) (by norm_num) |>.fderiv_right (m := 1) (by norm_num)).contDiffAt
    · simp [shiftAction,linearized,fieldConst]
  | @insert i s hi ih =>
    obtain ⟨g,hg,he⟩ := ih
    exact ⟨fieldLine (f i) g 1,(hf i).add hg,fun x => by
      rw [shiftAction_add hc,he,Finset.sum_insert hi]⟩

theorem PatchSolver.sum {ι : Type*} [Fintype ι] (hc : ellipticCharts F H h)
    {ψ : ι → X → ℝ} (hψ : ∀ i, PatchSolver α F H h (ψ i)) :
    PatchSolver α F H h (fun x => ∑ i, ψ i x) := by
  choose C hC hs using hψ
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => hC i),fun κ hk => ?_⟩
  choose R E he hr heq using (fun i => hs i κ hk)
  choose T ht hT using (fun w => combine_fields hc κ (fun i => R i w)
    (fun i => hr i w) Finset.univ)
  let k : ι → ℝ≥0 := fun i => ⟨C i * Real.sqrt (1/κ),mul_nonneg (hC i) (Real.sqrt_nonneg _)⟩
  refine ⟨T,fun w x => ∑ i, E i w x,?_,ht,fun w x => ?_⟩
  · have h₁ := HolderError.sum Finset.univ k E (fun i _ => he i)
    have h₂ : ∑ i, k i = ⟨(∑ i, C i) * Real.sqrt (1/κ),
        mul_nonneg (Finset.sum_nonneg (fun i _ => hC i)) (Real.sqrt_nonneg _)⟩ := by
      apply NNReal.eq
      rw [NNReal.coe_sum]
      exact (Finset.sum_mul _ _ _).symm
    rwa [h₂] at h₁
  · rw [hT,Finset.sum_mul,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => heq i w x)

/-- A finite smooth partition combines the patchwise solvers, including
the case of the empty manifold. -/
theorem PatchSolver.global [CompactSpace X] (hc : ellipticCharts F H h)
    (hs : ∀ p : X, ∃ U ∈ 𝓝 p, ∀ ψ : X → ℝ,
      ContMDiff 𝓘(ℝ,Rn n) 𝓘(ℝ,ℝ) ∞ ψ → tsupport ψ ⊆ U → PatchSolver α F H h ψ) :
    PatchSolver α F H h (fun _ => 1) := by
  choose U hU hsolve using hs
  obtain ⟨s,hcover⟩ := isCompact_univ.elim_finite_subcover (fun p => interior (U p))
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion_of_mem x (mem_interior_iff_mem_nhds.mpr (hU x)))
  let V : ↥s → Set X := fun p => interior (U p.val)
  have hv : univ ⊆ ⋃ p, V p := by
    intro x hx
    obtain ⟨p,hp⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨hp',hx'⟩ := mem_iUnion.mp hp
    exact mem_iUnion_of_mem (⟨p,hp'⟩ : ↥s) hx'
  obtain ⟨ψ,hψ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,Rn n)
    isClosed_univ V (fun _ => isOpen_interior) hv
  have heq : (fun x => ∑ p : ↥s, ψ p x) = fun _ => (1:ℝ) :=
    funext fun x => (finsum_eq_sum_of_fintype _).symm.trans (ψ.sum_eq_one (mem_univ x))
  rw [← heq]
  exact PatchSolver.sum hc (ψ := fun p => ψ p) (fun p => hsolve p.val _
    (ψ p).contMDiff ((hψ p).trans interior_subset))

/-- Choose the shift after summing all errors. A single shift works
for all data, with a strict contraction of the residual. -/
theorem PatchSolver.correct (hp : PatchSolver α F H h (fun _ => 1)) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ (R : HolderSpace α X ℝ → Field2 n X)
      (E : HolderSpace α X ℝ → HolderSpace α X ℝ) (k : ℝ≥0),
      ContractingWith k E ∧ (∀ w, ChartHolder α (R w)) ∧
      ∀ w x, shiftAction F H h κ (R w) x = holderEval α ℝ x (w - E w) := by
  obtain ⟨C,hC,hs⟩ := hp
  let κ := (C + 1)^2
  have hk : 1 ≤ κ := one_le_pow₀ (le_add_of_nonneg_left hC)
  obtain ⟨R,e,he,hr,h⟩ := hs κ hk
  let k : ℝ≥0 := ⟨C * Real.sqrt (1 / κ),by positivity⟩
  have hsmall : k < 1 := by
    rw [← NNReal.coe_lt_coe]
    change C * Real.sqrt (1 / (C+1)^2) < 1
    rw [one_div,Real.sqrt_inv,Real.sqrt_sq (by positivity),← div_eq_mul_inv]
    exact (div_lt_one (by positivity)).mpr (lt_add_one _)
  obtain ⟨E,hE,hEv⟩ := he.contracting hsmall
  refine ⟨κ,zero_lt_one.trans_le hk,R,E,k,hE,hr,fun w x => ?_⟩
  rw [h,one_mul,map_sub,hEv]

end FourDimensions.Internal
end
end
