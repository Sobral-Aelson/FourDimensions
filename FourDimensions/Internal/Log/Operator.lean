module

public import FourDimensions.Internal.Log.Extension
public import FourDimensions.Internal.Log.Separation
public import FourDimensions.Internal.Log.Compact
public import FourDimensions.Internal.Operator.Ellipticity
public import FourDimensions.Internal.Operator.Secants

/-! # The logarithmic operator with translation invariance -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

private lemma log_matrix_smooth (a : Param) (x : Sphere) :
    ContDiffAt ℝ ∞ (hessMatrix (logProfile a)) x.val :=
  hessMatrix_smooth ((logProfile_smooth a x.val (unitPoint x).property).of_le (by simp))

/-- A smooth elliptic operator compatible with every translate used in
the radial Hessian identity. Retain the constant tail for the perturbation. -/
theorem log_operator (a : Param) {c : ℝ} (hc : 0 < c) (h : HessianEstimate a c) :
    ∃ F : Sym → ℝ, ContDiff ℝ ∞ F ∧ elliptic F ∧
      (∃ g : ↥(normalSpace Bspace) → ℝ, (∀ M, F M = tr M / 4 + g (project Bspace M)) ∧
        ∃ R k : ℝ, 0 < R ∧ ∀ y : ↥(normalSpace Bspace), R ≤ ‖y‖ → g y = k) ∧
      F 0 = 0 ∧ ∀ x : Sphere, ∀ Z ∈ Bspace, F (logImage a x + Z) = 0 := by
  obtain ⟨hb,hs⟩ := log_separated a hc h
  have hw := Bspace_trace
  have hK := logImage_compact a
  let S := range (logImage a)
  let _ : CompactSpace ↥S := isCompact_iff_compactSpace.mp hK
  let J : ↥S → Sym := fun x => x.val
  have hcrit := criterion_range hw (logImage_lip a) hb hs
  have hJL : ∃ L : ℝ, 0 < L ∧ ∀ x y, ‖J x - J y‖ ≤ L * dist x y := by
    refine ⟨1,zero_lt_one,fun x y => ?_⟩
    rw [one_mul, Subtype.dist_eq, dist_eq_norm]
  obtain ⟨_,hz,f,κ,hp,h1,hf0,hf,hsec⟩ :=
    secant_data Bspace hw J continuous_subtype_val hcrit hJL
  obtain ⟨b,hb',hl⟩ := projected_lower hw projectiveDist_comm hb
  let H := hessMatrix (logProfile a)
  let j := (project Bspace) ∘ H
  have hr : range ((project Bspace) ∘ J) = range (fun x : Sphere => j x.val) := by
    ext z
    constructor
    · rintro ⟨⟨M,⟨x,rfl⟩⟩,rfl⟩
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨⟨logImage a x,mem_range_self x⟩,rfl⟩
  rw [hr] at hz hsec
  have hπ : ContDiff ℝ ∞ (project Bspace) :=
    @ContinuousLinearMap.contDiff ℝ Sym ↥(normalSpace Bspace) _ inferInstance inferInstance
      inferInstance inferInstance ∞ (project Bspace)
  have hj (x : Sphere) : ContDiffAt ℝ ∞ j x.val :=
    hπ.comp_contDiffAt _ (log_matrix_smooth a x)
  have he (x y : Sphere) (heq : x.val = -y.val) : j x.val = j y.val :=
    congrArg (project Bspace) (logImage_neg a x y heq)
  have hk : IsCompact (range (fun x : Sphere => j x.val)) := by
    rw [← hr]
    exact isCompact_range (hπ.continuous.comp continuous_subtype_val)
  let g₀ := fun y => -(trCLM (H y) / 4)
  have hg (x : Sphere) : ContDiffAt ℝ ∞ g₀ x.val :=
    ((trCLM.contDiff.comp_contDiffAt _ (log_matrix_smooth a x)).div_const 4).neg
  have heq (x : Sphere) : f (j x.val) = g₀ x := hf ⟨logImage a x,mem_range_self x⟩
  let L : ↥(normalSpace Bspace) → ℝ := fun x => supportMax Bspace x
  have hL : SlopeControl L :=
    ⟨support_lower Bspace hw, fun v => support_upper Bspace hw v,
      fun x y => support_add_le Bspace hw x y, fun t ht v => support_smul Bspace hw t ht.le v⟩
  obtain ⟨g,k,hk0,hk1,hg',hd,hconst,hmatch⟩ :=
    @extend_sphere ↥(normalSpace Bspace) inferInstance inferInstance inferInstance L hL
      j hj he b hb' hl f g₀ hg heq hk hz κ hp h1 hsec
  refine ⟨fun M => tr M / 4 + g (project Bspace M),
    (trCLM.contDiff.div_const 4).add (hg'.comp hπ), elliptic_of_slope Bspace hw g hk0 hk1 hd,
    ⟨g,fun _ => rfl,hconst⟩,?_,?_⟩
  · change tr 0 / 4 + g (project Bspace 0) = 0
    rw [tr_zero, map_zero, hmatch _ (mem_insert _ _), hf0]
    norm_num
  · intro x Z hZ
    change tr (logImage a x + Z) / 4 + g (project Bspace (logImage a x + Z)) = 0
    rw [tr_add, hw Z hZ, add_zero, map_add, project_kill Bspace Z hZ, add_zero]
    change tr (logImage a x) / 4 + g (j x.val) = 0
    rw [hmatch _ (Or.inr ⟨x,rfl⟩), heq]
    exact add_neg_cancel _

end FourDimensions.Internal
end
end

