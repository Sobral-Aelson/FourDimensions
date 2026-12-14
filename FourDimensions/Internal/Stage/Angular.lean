module

public import FourDimensions.Internal.Stage.Apply
public import FourDimensions.Internal.Stage.LiftSmooth
public import FourDimensions.Internal.Stage.Criteria
public import FourDimensions.Internal.Stage.Pullback
public import FourDimensions.Internal.Application.Logarithmic

/-! # The projective application of Proposition 6.1 -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace Manifold

namespace FourDimensions.Internal


/-- The angular conclusion for every parameter in the Hessian estimate. -/
theorem angular_relative (analysis : ClassicalAnalysis.{0}) (geo : ClassicalGeometry)
    (a : Param) {c : ℝ} (hc : 0 < c) (h : HessianEstimate a c) :
    ∃ (k : Sphere → ℝ) (G : Sym → ℝ),
      (∀ x : Sphere, k ⟨-x.val, by rw [norm_neg, x.property]⟩ = k x) ∧ smooth_sphere k ∧
      elliptic G ∧ rational_no_poles G ∧ G 0 = 0 ∧ viscosity G (angular a k) := by
  obtain ⟨X,_,_,_,_,p,hm,hs,hp,hd,ch⟩ := geo.projective
  obtain ⟨h₀,hl,hbase⟩ := exists_angular_base a hp
  have hh : ContMDiff 𝓘(ℝ, Rn 3) 𝓘(ℝ, ℝ) ∞ h₀ :=
    quotient_desc ch hl (fun x _ => (liftScalar_value p h₀ x).symm)
  let f₀ : Field2 3 X := ⟨h₀,hh.of_le (by simp)⟩
  obtain ⟨H,hH⟩ := angular_descend a hp (fun f => quotient_pull ch (by simp) f.property)
  let g := fun f : Field2 3 X => angular a (angularLift p f.val)
  have heval (f) (x : Punctured) (hx : ‖x.val‖ = 1) :
      H f (p x) = hessMatrix (g f) x.val := hH f ⟨x.val,hx⟩
  have hsm : ContMDiff 𝓘(ℝ, Rn 3) 𝓘(ℝ, Sym) ∞ (H f₀) :=
    quotient_desc ch (g := hessMatrix (g f₀))
      (fun x hx => hessMatrix_smooth ((angularLift_regular a hp hl x hx).of_le (by simp)))
      (heval f₀)
  have hj (x : Sphere) : H f₀ (p (unitPoint x)) = logImage a x := by
    rw [hH]
    change hessMatrix (angular a (angularLift p h₀)) x.val = logImage a x
    rw [hbase]
    rfl
  have hcrit := angular_criterion a hc h hp hs hd hj
  have hd' (x : Rn 4) (hx : x ≠ 0) :
      ContDiffAt ℝ ∞ (fun y => a.val * B y * Real.log ‖y‖) x :=
    (contDiffAt_const.mul cross_terms_smooth.1.contDiffAt).mul
      ((contDiffAt_id.norm ℝ hx).log (norm_ne_zero_iff.mpr hx))
  have he' (F : Sym → ℝ) (hf : ContDiff ℝ ∞ F) (he : elliptic F) :=
    pullback_charts ch (Or.inl hp) _ hd' g
      (fun f x => (angularLift_value a hp f.val x).trans (add_comm _ _)) H heval f₀ hf he
  obtain ⟨f,G,hf,_,he,hr,ho,hz⟩ :=
    perturb_on_quotient analysis Bspace Bspace_trace hm H f₀ hh hsm hcrit he' (δ := 1) one_pos
  have hsf := angularLift_smooth (quotient_pull ch le_rfl hf)
  have hev := angularLift_even hp f.val
  refine ⟨angularLift p f.val,G,hev,hsf,he,hr,ho,angular_viscosity a hsf hev he ?_⟩
  intro x
  rw [← hH]
  exact hz _

end FourDimensions.Internal
end
end

