module

public import FourDimensions.Internal.Stage.ChainRule
public import FourDimensions.Internal.Periodic.Image

/-! # Matrix form of the weighted two-jet identity -/

public section
noncomputable section
set_option autoImplicit false

namespace FourDimensions.Internal

variable {n : ℕ}

private theorem form_fin_sum (M : Fin n → Sym) (w : Rn 4) :
    form (∑ i, M i) w w = ∑ i, form (M i) w w :=
  map_sum (formCLM w w) M Finset.univ

/-- The diagonal coordinate conditions on the same coefficient matrices
give the full matrix identity of the affine second-order operator. -/
theorem weighted_matrix (φ : Rn 4 → Rn n) (r d : Rn 4 → ℝ) (x : Rn 4)
    (hφ : ContDiffAt ℝ 2 φ x) (hr : ContDiffAt ℝ 2 r x) (hd : ContDiffAt ℝ 2 d x)
    (f : Rn n → ℝ) (hf : ContDiffAt ℝ 2 f (φ x)) (b : Fin n → Sym) (a : Fin n → Fin n → Sym)
    (hb : ∀ i w, form (b i) w w = ((2 * fderiv ℝ r x w) • fderiv ℝ φ x w +
      r x • fderiv ℝ (fderiv ℝ φ) x w w) i)
    (ha : ∀ i j w, form (a i j) w w = r x * (fderiv ℝ φ x w i * fderiv ℝ φ x w j)) :
    let v := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
    hessMatrix (fun y => d y + r y * f (φ y)) x =
      hessMatrix d x + f (φ x) • hessMatrix r x +
      (∑ i, fderiv ℝ f (φ x) (v i) • b i) +
      ∑ i, ∑ j, fderiv ℝ (fderiv ℝ f) (φ x) (v i) (v j) • a i j := by
  intro v
  apply sym_eq_of_form
  intro w
  have hs : ContDiffAt ℝ 2 (fun y => d y + r y * f (φ y)) x :=
    hd.add (hr.mul (hf.comp x hφ))
  simp only [form_add,form_smul,form_fin_sum,hb,ha,
    ← (hessMatrix_spec hs).2.2,← (hessMatrix_spec hd).2.2,← (hessMatrix_spec hr).2.2]
  let u := (2 * fderiv ℝ r x w) • fderiv ℝ φ x w + r x • fderiv ℝ (fderiv ℝ φ) x w w
  let t := fderiv ℝ φ x w
  have h := weighted_chain φ r d x hφ hr hd f hf w
  rw [← sum_single_linear _ u,← sum_single_bilinear _ t,Finset.mul_sum] at h
  apply h.trans
  refine congrArg (fun z => diagH d x w + f (φ x) * diagH r x w +
    (∑ i, fderiv ℝ f (φ x) (v i) * u i) + z) ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold v t
  ring

end FourDimensions.Internal
end
end
