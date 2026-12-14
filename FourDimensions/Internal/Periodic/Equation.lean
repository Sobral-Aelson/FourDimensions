module

public import FourDimensions.Internal.Periodic.Construct
public import FourDimensions.Internal.Periodic.Cover
public import FourDimensions.Internal.Periodic.Separation
public import FourDimensions.Internal.Periodic.Lipschitz
public import FourDimensions.Internal.Viscosity.Punctured

/-! # The smooth elliptic equation for the periodic solution -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

private lemma periodic_range (a : Param) (ε : ℝ) :
    Set.image (hessMatrix (periodicV a ε)) {x | x ≠ 0} = range (periodicImage a ε) := by
  ext M
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,x.property,rfl⟩

private lemma periodic_matrix_smooth (a : Param) (ε : ℝ) :
    ContDiffOn ℝ ∞ (hessMatrix (periodicV a ε)) {x | x ≠ 0} := by
  intro x hx
  exact (hessMatrix_smooth (n := ∞) ((periodicV_smooth a ε x hx).of_le
    (by simp))).contDiffWithinAt

private lemma periodic_operator (a : Param) {ε : ℝ} (he : 0 < ε)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ x y : Punctured, C * periodicDist ε x y ≤
      supportMax ⊥ (periodicImage a ε x - periodicImage a ε y))
    (hs : ∀ x : Punctured, 0 < supportMax ⊥ (periodicImage a ε x) ∧
      0 < supportMax ⊥ (-periodicImage a ε x)) :
    ∃ F : Sym → ℝ, elliptic F ∧ ContDiff ℝ ∞ F ∧ F 0 = 0 ∧
      ∀ x ∈ {x : Rn 4 | x ≠ 0}, F (hessMatrix (periodicV a ε) x) = 0 := by
  have hw : ∀ Z ∈ (⊥ : Submodule ℝ Sym), tr Z = 0 := by
    intro Z hZ
    rw [Submodule.mem_bot] at hZ
    rw [hZ, tr_zero]
  let W : Submodule ℝ Sym := ⊥
  let H := hessMatrix (periodicV a ε)
  have hh := periodic_matrix_smooth a ε
  have hc : IsCompact (Set.image H {x | x ≠ 0}) := by
    dsimp only [H]
    rw [periodic_range]
    exact periodicImage_compact a he
  have hcrit : criterion W (fun x : ↥(Set.image H {x | x ≠ 0}) => x.val) := by
    dsimp only [H]
    rw [periodic_range]
    exact criterion_range hw (periodicImage_lip a he) hb hs
  have hp : ContDiff ℝ ∞ (project W) :=
    @ContinuousLinearMap.contDiff ℝ Sym ↥(normalSpace W) _ inferInstance inferInstance
      inferInstance inferInstance ∞ (project W)
  have hl := projected_lower hw (periodicDist_comm ε) hb
  have hcov := @periodic_cover ↥(normalSpace W) inferInstance inferInstance ε he
    ((project W) ∘ H) (hp.comp_contDiffOn hh) hl (fun t z y ht hz =>
      congrArg (project W) (periodicLift_eq a he t z y ht hz))
  exact operator_of_image W hw isOpen_ne H hh hc hcrit hcov.1 hcov.2

/-- The smooth elliptic periodic solution is available for every small enough
frequency after the parameter has been fixed. -/
theorem periodic_solution (a : Param) {c : ℝ} (hc : 0 < c) (h : HessianEstimate a c) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ F : Sym → ℝ, elliptic F ∧ ContDiff ℝ ∞ F ∧ F 0 = 0 ∧
        viscosity F (periodicV a ε) := by
  obtain ⟨ε₀,h₀,h'⟩ := periodic_separated a hc h
  refine ⟨ε₀,h₀,?_⟩
  intro ε he hε
  obtain ⟨hb,hs⟩ := h' ε he hε
  obtain ⟨F,hell,hd,h0,hz⟩ := periodic_operator a he hb hs
  refine ⟨F,hell,hd,h0,viscosity_of_punctured hd.continuous hell
    (periodicV_differentiable a ε) (fun x hx => (periodicV_smooth a ε x hx).of_le (by simp)) ?_⟩
  exact fun x hx => ⟨_,periodicImage_spec a ε ⟨x,hx⟩,hz x hx⟩

end FourDimensions.Internal
end
end

