module

public import FourDimensions.Internal.Stage.Apply
public import FourDimensions.Internal.Stage.LiftSmooth
public import FourDimensions.Internal.Stage.Criteria
public import FourDimensions.Internal.Stage.Pullback
public import FourDimensions.Internal.Application.Logarithmic

/-! # The periodic application of Proposition 6.1 -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace Manifold

namespace FourDimensions.Internal


/-- Uniform control on the phase cylinder preserves a strict gap, so the
new rational equation has a solution with no second derivative at zero. -/
theorem periodic_relative (analysis : ClassicalAnalysis.{0}) (geo : ClassicalGeometry)
    (a : Param) {c : ℝ} (hc : 0 < c) (h : HessianEstimate a c) :
    ∃ (G : Sym → ℝ) (v : Rn 4 → ℝ), elliptic G ∧ ContDiff ℝ ∞ G ∧
      rational_no_poles G ∧ G 0 = 0 ∧ viscosity G v ∧
      ContDiffOn ℝ ∞ v {x | x ≠ 0} ∧ lip_gradient v univ ∧
      ¬ DifferentiableAt ℝ (fderiv ℝ v) 0 := by
  obtain ⟨ε,he,hcrit⟩ := periodic_criterion a hc h
  obtain ⟨X,_,_,_,_,p,hm,hs,hp,hd,ch⟩ := geo.cylinder ε he
  obtain ⟨h₀,hl,hbase,hval⟩ := exists_periodic_base a he hp
  have hh : ContMDiff 𝓘(ℝ, Rn 4) 𝓘(ℝ, ℝ) ∞ h₀ :=
    quotient_desc ch hl (fun x _ => (liftScalar_value p h₀ x).symm)
  let f₀ : Field2 4 X := ⟨h₀,hh.of_le (by simp)⟩
  obtain ⟨H,hH⟩ := periodic_descend he hp (fun f => quotient_pull ch (by simp) f.property)
  let g := fun f : Field2 4 X => phaseWave ε (periodicLiftField ε p f.val) 0
  have hsm : ContMDiff 𝓘(ℝ, Rn 4) 𝓘(ℝ, Sym) ∞ (H f₀) :=
    quotient_desc ch (g := hessMatrix (g f₀))
      (fun x hx => hessMatrix_smooth ((periodicLiftField_regular he hp hl x hx).of_le (by simp)))
      (fun x _ => hH f₀ x)
  have hj (x : Punctured) : H f₀ (p x) = periodicImage a ε x := by
    rw [hH]
    change hessMatrix (phaseWave ε (periodicLiftField ε p h₀) 0) x.val = periodicImage a ε x
    rw [hval]
    rfl
  have he' (F : Sym → ℝ) (hf : ContDiff ℝ ∞ F) (hell : elliptic F) :=
    pullback_charts ch (Or.inr ⟨ε,he,hp⟩) (fun _ => 0) (fun _ _ => contDiffAt_const) g
      (fun f x => (periodicLiftField_value he hp f.val x).trans (zero_add _).symm)
      H (fun f x _ => hH f x) f₀ hf hell
  have hδ := div_pos a.property.1 he
  have hw : ∀ Z ∈ (⊥ : Submodule ℝ Sym), tr Z = 0 := by
    intro Z hZ
    rw [show Z = 0 from hZ,tr_zero]
  obtain ⟨f,G,hf,hclose,hell,hr,ho,hz⟩ := perturb_on_quotient analysis ⊥ hw hm H f₀ hh hsm
    (hcrit X p hs hd (H f₀) hj) he' (half_pos hδ)
  obtain ⟨_,w,_,_,hw',_⟩ := exists_waveBase a ε
  have hsep : periodicLiftField ε p f.val ↑Real.pi w < periodicLiftField ε p f.val 0 w := by
    apply separated_phases w (waveBase_gap a ε w hw')
    intro t x
    rw [← hbase]
    exact lt_of_le_of_lt (hclose _) (half_lt_self hδ)
  have hsf := periodicLiftField_smooth he hp (quotient_pull ch le_rfl hf)
  apply wave_solution he hsf w hsep hell hr ho
  intro t x
  have hess := phaseSample_hessian he hsf t.toReal x
  rw [Real.Angle.coe_toReal] at hess
  rw [← hess,← hH]
  simpa only [add_zero] using hz (p (phaseSample ε t.toReal x)) 0 (Submodule.zero_mem _)

end FourDimensions.Internal
end
end

