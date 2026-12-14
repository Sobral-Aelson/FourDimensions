module

public import FourDimensions.Internal.Stage.PatchSolver
public import FourDimensions.Internal.Stage.ChartLift
public import FourDimensions.Internal.Stage.ShiftCoordinates
import FourDimensions.Internal.Stage.InteriorCutoffJet
import FourDimensions.Internal.Stage.JetTransition

/-! # Extending a supported Euclidean two-jet by zero -/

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


variable {e : OpenPartialHomeomorph X (Rn n)} {K : Set (Rn n)} {g : Rn n → ℝ}


omit [ChartedSpace (Rn n) X] [IsManifold 𝓘(ℝ, Rn n) ∞ X] in
theorem chartPull_support (hK : IsCompact K) (hsub : K ⊆ e.target)
    (hg : tsupport g ⊆ K) : tsupport (chartPull e g) ⊆ e.source := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := tsupport_chartPull_subset hK hsub hg hx
  exact e.map_target (hsub hy)

omit [ChartedSpace (Rn n) X] [IsManifold 𝓘(ℝ, Rn n) ∞ X] in
theorem chartPull_coordinates (e : OpenPartialHomeomorph X (Rn n))
    (g : Rn n → ℝ) {y : Rn n} (hy : y ∈ e.target) :
    (chartPull e g ∘ e.symm) =ᶠ[𝓝 y] g := by
  filter_upwards [e.open_target.mem_nhds hy] with z hz
  rw [Function.comp_apply,chartPull_of_mem e g (e.map_target hz),e.right_inv hz]

/-- Locality of the affine coefficient formula gives locality of the
shifted action. No regularity beyond the actual C² variations is needed. -/
theorem shiftAction_zero (hc : ellipticCharts F H h) {f : Field2 n X}
    {p : X} (h0 : p ∉ tsupport f.val) (κ : ℝ) : shiftAction F H h κ f p = 0 := by
  let d := chartAt (Rn n) p
  have hd : d ∈ atlas (Rn n) X := chart_mem_atlas _ _
  have hp : p ∈ d.source := mem_chart_source _ _
  have hy := d.map_source hp
  obtain ⟨_,_,_,_,ha,_⟩ := hc _ hd
  have he : (f.val ∘ d.symm) =ᶠ[𝓝 (d p)] ((fieldConst n X 0).val ∘ d.symm) := by
    have ht := (d.continuousAt_symm hy).tendsto
    rw [d.left_inv hp] at ht
    exact (notMem_tsupport_iff_eventuallyEq.mp h0).comp_tendsto ht
  have hH : H f p = H (fieldConst n X 0) p := by
    have h₀ := ha.2.2.2.2 f _ hy
    have h₁ := ha.2.2.2.2 (fieldConst n X 0) _ hy
    rw [d.left_inv hp] at h₀ h₁
    rw [h₀,h₁,he.eq_of_nhds,he.fderiv_eq,he.fderiv.fderiv_eq]
  simp only [shiftAction,linearized,hH,sub_self,map_zero,image_eq_zero_of_notMem_tsupport h0,
    zero_mul,mul_zero]

theorem chartPull_regular (he : e ∈ atlas (Rn n) X) (hs : tsupport (chartPull e g) ⊆ e.source)
    (hg : ContDiff ℝ 2 g) (hα : ∀ y, LocalPower α (fderiv ℝ (fderiv ℝ g)) y) :
    ∃ f : Field2 n X, f.val = chartPull e g ∧ ChartHolder α f := by
  have hf : ContMDiff 𝓘(ℝ,Rn n) 𝓘(ℝ,ℝ) 2 (chartPull e g) := by
    intro p
    by_cases hp : p ∈ e.source
    · have hd : ContMDiffAt 𝓘(ℝ,Rn n) 𝓘(ℝ,Rn n) 2 e p :=
        (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hp).of_le
          (show (2 : ℕ∞ω) ≤ ∞ by simp)
      apply (hg.contMDiff.contMDiffAt.comp p hd).congr_of_eventuallyEq
      filter_upwards [e.open_source.mem_nhds hp] with z hz
      exact chartPull_of_mem _ _ hz
    · exact (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@hs p) hp))
  refine ⟨⟨_,hf⟩,rfl,?_⟩
  intro d hd y hy
  change LocalPower α (fderiv ℝ (fderiv ℝ (chartPull e g ∘ d.symm))) y
  by_cases hp : d.symm y ∈ e.source
  · have h₁ : ContMDiffAt 𝓘(ℝ,Rn n) 𝓘(ℝ,Rn n) ∞ d.symm y :=
      (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas hd)).contMDiffAt (d.open_target.mem_nhds hy)
    have h₂ : ContMDiffAt 𝓘(ℝ,Rn n) 𝓘(ℝ,Rn n) ∞ e (d.symm y) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hp
    have heq : chartPull e g ∘ d.symm =ᶠ[𝓝 y] g ∘ (e ∘ d.symm) := by
      filter_upwards [(d.continuousAt_symm hy).preimage_mem_nhds
        (e.open_source.mem_nhds hp)] with z hz
      exact chartPull_of_mem _ _ hz
    exact (holder_hessian_comp (h₂.comp y h₁).contDiffAt hg.contDiffAt
      (hα _)).congr heq.fderiv.fderiv.symm
  · have heq : chartPull e g ∘ d.symm =ᶠ[𝓝 y] (fun _ => (0:ℝ)) :=
      (notMem_tsupport_iff_eventuallyEq.mp (mt (@hs _) hp)).comp_tendsto
        (d.continuousAt_symm hy).tendsto
    have hconst : ContDiff ℝ 3 (fun _ : Rn n => (0:ℝ)) := contDiff_const
    exact (localPower_of_smooth α ((hconst.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).contDiffAt).congr heq.fderiv.fderiv.symm

end FourDimensions.Internal
end
end
