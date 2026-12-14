module

public import FourDimensions.Internal.Rational.HolderEquation
public import FourDimensions.Internal.Rational.Linearization

/-! # Partial derivatives of the Hölder equation at the base field -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {Q U X : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [MetricSpace X]
  {α : Ioo (0 : ℝ) 1}

open scoped Manifold

variable {n : ℕ} [ChartedSpace (Rn n) X] [IsManifold 𝓘(ℝ, Rn n) ∞ X]
  {F : Sym → ℝ} {H : Field2 n X → X → Sym} {h₀ : Field2 n X}

/-- The two partial derivatives for a bounded realization of the matrix
field. The coefficient of the parameter is evaluation on the base image.
The derivative in the field agrees with the actual chart linearization. -/
theorem holder_partials (hc : ellipticCharts F H h₀)
    (hz : ∀ x, F (H h₀ x) = 0) (u : U → Field2 n X)
    (M : HolderSpace α X Sym) (A : U →L[ℝ] HolderSpace α X Sym)
    (hM : ∀ x, holderEval α Sym x M = H h₀ x)
    (hA : ∀ v x, holderEval α Sym x (A v) = H (u v) x - H (fieldConst n X 0) x)
    {b : Sym → Q →L[ℝ] ℝ} (hb : ContDiff ℝ 2 b) (q₀ : Q)
    (hF : ∀ z, F z = tr z / 4 + b z q₀) :
    ∃ (P : Q × U → HolderSpace α X ℝ) (R : Q →L[ℝ] HolderSpace α X ℝ)
      (L : U →L[ℝ] HolderSpace α X ℝ), ContDiff ℝ 1 P ∧ P (q₀,0) = 0 ∧
      fderiv ℝ P (q₀,0) = R.coprod L ∧
      (∀ q v x, let z := H (fieldLine h₀ (u v) 1) x
        holderEval α ℝ x (P (q,v)) = tr z / 4 + b z q) ∧
      (∀ q x, holderEval α ℝ x (R q) = b (H h₀ x) q) ∧
      ∀ v x, holderEval α ℝ x (L v) = linearized F H h₀ (u v) x := by
  obtain ⟨P,hP,hp⟩ := exists_holder_equation M A hb
  let d := fderiv ℝ P (q₀,0)
  let R := d.comp (ContinuousLinearMap.inl ℝ Q U)
  let L := d.comp (ContinuousLinearMap.inr ℝ Q U)
  have hd : HasFDerivAt P d (q₀,0) := (hP.differentiable one_ne_zero _).hasFDerivAt
  have he (q x) : holderEval α ℝ x (P (q,0)) =
      tr (H h₀ x) / 4 + b (H h₀ x) q := by
    simpa only [map_zero,add_zero,hM] using hp q 0 x
  refine ⟨P,R,L,hP,?_,?_,?_,?_,?_⟩
  · apply holderEval_ext
    intro x
    rw [he, ← hF, hz, map_zero]
  · apply ContinuousLinearMap.ext
    rintro ⟨q,v⟩
    change d (q,v) = d (q,0) + d (0,v)
    rw [← map_add]
    simp
  · intro q v x
    simpa only [hc.fieldLine_eq,one_smul,map_add,hM,hA] using hp q v x
  · intro q x
    change holderEval α ℝ x (d (q,0)) = _
    have ht : HasDerivAt (fun t : ℝ => (q₀, (0 : U)) + t • (q, (0 : U))) (q,0) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const
        (q, (0 : U))).const_add (q₀, (0 : U))
    have ha := (holderEval α ℝ x).hasFDerivAt.comp_hasDerivAt 0
      (hd.comp_hasDerivAt_of_eq 0 ht (by simp))
    have hk : HasDerivAt (fun t : ℝ => (tr (H h₀ x) / 4 + b (H h₀ x) q₀) +
        t • b (H h₀ x) q) (b (H h₀ x) q) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const
        (b (H h₀ x) q)).const_add (tr (H h₀ x) / 4 + b (H h₀ x) q₀)
    apply ha.unique
    apply hk.congr_of_eventuallyEq
    filter_upwards with t
    simp only [Function.comp_apply,Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero,he,
      map_add,map_smul,add_assoc]
  · intro v x
    apply eval_linearized hc hd (holderEval α ℝ x) (0,v) (u v) x
    filter_upwards with t
    simp only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero,zero_add,hp,
      map_add,map_smul,hM,hA,hc.fieldLine_eq,hF]

end FourDimensions.Internal
end
end

