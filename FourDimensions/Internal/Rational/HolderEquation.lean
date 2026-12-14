module

public import FourDimensions.Internal.Rational.HolderDerivative
public import FourDimensions.Internal.Operator.Matrix

/-! # The two variables of the perturbation equation -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {Q U X : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [MetricSpace X]
  {α : Ioo (0 : ℝ) 1}

/-- Constant fields depend continuously and linearly on the parameter. -/
theorem exists_holder_constant (α : Ioo (0 : ℝ) 1) (X Q : Type*) [MetricSpace X]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] :
    ∃ c : Q →L[ℝ] HolderSpace α X Q, ∀ q x, holderEval α Q x (c q) = q := by
  have h (q : Q) : ∃ u : HolderSpace α X Q, ‖u‖ ≤ ‖q‖ ∧ ∀ x, holderEval α Q x u = q := by
    apply (holderSpace_ball (α := α) (fun _ : X => q) (norm_nonneg q)).mpr
    refine ⟨fun _ => le_rfl,fun x y => ?_⟩
    rw [sub_self, norm_zero]
    positivity
  choose g hg he using h
  let l : Q →ₗ[ℝ] HolderSpace α X Q := {
    toFun := g
    map_add' := fun q r => holderEval_ext fun x => by rw [he, map_add, he, he]
    map_smul' := fun a q => holderEval_ext fun x => by rw [he, map_smul, he]; rfl }
  exact ⟨l.mkContinuous 1 (fun q => by rw [one_mul]; exact hg q),he⟩

/-- Joint C¹ dependence on the function parameter and the field
variation. The dual-valued evaluation b includes the projection and
stereographic substitution. The base field is M and A is its linear part. -/
theorem exists_holder_equation (M : HolderSpace α X Sym) (A : U →L[ℝ] HolderSpace α X Sym)
    {b : Sym → Q →L[ℝ] ℝ} (hb : ContDiff ℝ 2 b) :
    ∃ P : Q × U → HolderSpace α X ℝ, ContDiff ℝ 1 P ∧
      ∀ q u x, let H := holderEval α Sym x (M + A u)
      holderEval α ℝ x (P (q,u)) = tr H / 4 + b H q := by
  obtain ⟨c,hc⟩ := exists_holder_constant α X Q
  have ht : ContDiff ℝ 2 (fun z => tr z / 4) := trCLM.contDiff.div_const 4
  let Z := fun p : Q × U => M + A p.2
  have hZ : ContDiff ℝ 1 Z := contDiff_const.add (A.contDiff.comp contDiff_snd)
  let B := holderComp (α := α) (X := X) (hb.of_le (by norm_num))
  let T := holderComp (α := α) (X := X) (ht.of_le (by norm_num))
  let P := fun p : Q × U => T (Z p) + holderApply α X Q ℝ (B (Z p)) (c p.1)
  have hB : ContDiff ℝ 1 B := holderComp_C1 α X hb
  have hT : ContDiff ℝ 1 T := holderComp_C1 α X ht
  have hd : ContDiff ℝ 1 (fun p => holderApply α X Q ℝ (B (Z p))) :=
    (@ContinuousLinearMap.contDiff ℝ (HolderSpace α X (Q →L[ℝ] ℝ))
      (HolderSpace α X Q →L[ℝ] HolderSpace α X ℝ) _ inferInstance inferInstance
      inferInstance inferInstance 1 (holderApply α X Q ℝ)).comp (hB.comp hZ)
  have hq : ContDiff ℝ 1 (fun p : Q × U => c p.1) := c.contDiff.comp contDiff_fst
  refine ⟨P,(hT.comp hZ).add (hd.clm_apply hq),?_⟩
  intro q u x
  simp only [P, Z, T, B, map_add, holderComp_eval, holderApply_eval, hc]

end FourDimensions.Internal
end
end

