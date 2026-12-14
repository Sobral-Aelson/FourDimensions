module

public import FourDimensions.Statements.Rn

/-! # Hessian signs and positive principal symbols

A positive semidefinite matrix factors as a sum of real dyads. This lets us
pair the Hessian with a principal symbol without imposing symmetry on the
given array of coefficients.
-/

public section
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped Matrix MatrixOrder

namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

private lemma second_deriv_min {g : ℝ → ℝ} (h : IsLocalMin g 0)
    (hc : ContinuousAt g 0) : 0 ≤ deriv (deriv g) 0 := by
  by_contra! hn
  have hM := isLocalMax_of_deriv_deriv_neg hn h.deriv_eq_zero hc
  have he : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [h, hM] with y hy hy'
    exact le_antisymm hy' hy
  have hz := he.deriv.deriv_eq
  rw [deriv_const', deriv_const] at hz
  exact hn.ne hz

/-- The second Fréchet derivative of a real C² function at a local minimum
is nonnegative on the diagonal. -/
theorem hessian_nonneg_min {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hm : IsLocalMin f x) (v : E) : 0 ≤ fderiv ℝ (fderiv ℝ f) x v v := by
  let l := fun t : ℝ => x + t • v
  have hl (t : ℝ) : HasDerivAt l v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have h0 : x = l 0 := by simp [l]
  have hc : Tendsto l (𝓝 0) (𝓝 x) := h0.symm ▸ (hl 0).continuousAt
  have eq : deriv (f ∘ l) =ᶠ[𝓝 0] fun t => fderiv ℝ f (l t) v := by
    filter_upwards [hc.eventually (hf.eventually (by simp))] with t ht
    exact ((ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have dd := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hl 0) h0
  have ev := dd.clm_apply (hasDerivAt_const (0 : ℝ) v)
  rw [map_zero, add_zero] at ev
  rw [← eq.deriv_eq.trans ev.deriv]
  apply second_deriv_min
  · change ∀ᶠ t : ℝ in 𝓝 0, f (l 0) ≤ f (l t)
    rw [← h0]
    exact hc.eventually hm
  · rw [ContinuousAt, Function.comp_apply, ← h0]
    exact hf.continuousAt.tendsto.comp hc

/-- The second Fréchet derivative is nonpositive at a local maximum. -/
theorem hessian_nonpos_max {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hm : IsLocalMax f x) (v : E) : fderiv ℝ (fderiv ℝ f) x v v ≤ 0 := by
  have h := hessian_nonneg_min (f := -f) hf.neg hm.neg v
  have hn : fderiv ℝ (-f) = -(fderiv ℝ f) := funext fun _ => fderiv_neg
  rw [hn, fderiv_neg] at h
  exact neg_nonneg.mp h

private lemma dyad_pairing {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    {A : Fin n → Fin n → ℝ} (hA : ∀ z : Rn n, 0 ≤ ∑ i, ∑ j, (z i * z j) * A i j) :
    0 ≤ ∑ i, ∑ j, M i j * A i j := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_trivial, Finset.sum_mul]
  calc
    0 ≤ ∑ k, ∑ i, ∑ j, R k i * R k j * A i j :=
      Finset.sum_nonneg fun k _ => hA (WithLp.toLp 2 (R k))
    _ = ∑ i, ∑ k, ∑ j, R k i * R k j * A i j := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- A nonnegative principal symbol pairs nonnegatively with any symmetric
positive semidefinite bilinear form evaluated on coordinate vectors. -/
theorem dyad_contraction_nonneg {A : Fin n → Fin n → ℝ}
    (hA : ∀ z : Rn n, 0 ≤ ∑ i, ∑ j, (z i * z j) * A i j)
    (v : Fin n → E) (D : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ x y, D x y = D y x) (hd : ∀ x, 0 ≤ D x x) :
    0 ≤ ∑ i, ∑ j, D (v i) (v j) * A i j := by
  let M := Matrix.of fun i j => D (v i) (v j)
  suffices hM : M.PosSemidef from dyad_pairing hM hA
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    exact hs _ _
  · intro z
    have h := hd (∑ i, z i • v i)
    rw [map_sum D, sum_apply] at h
    simp only [map_smul D, smul_apply, map_sum, map_smul, smul_eq_mul] at h
    simpa only [star_trivial, dotProduct, Matrix.mulVec, M, Matrix.of_apply,
      Finset.mul_sum, mul_comm, mul_left_comm] using h

/-- The corresponding contraction inequality for negative semidefinite forms. -/
theorem dyad_contraction_nonpos {A : Fin n → Fin n → ℝ}
    (hA : ∀ z : Rn n, 0 ≤ ∑ i, ∑ j, (z i * z j) * A i j)
    (v : Fin n → E) (D : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ x y, D x y = D y x) (hd : ∀ x, D x x ≤ 0) :
    ∑ i, ∑ j, D (v i) (v j) * A i j ≤ 0 := by
  have h := dyad_contraction_nonneg hA v (-D)
    (fun x y => congrArg Neg.neg (hs x y)) (fun x => neg_nonneg.mpr (hd x))
  simpa only [neg_apply, neg_mul, Finset.sum_neg_distrib,
    neg_nonneg] using h

end FourDimensions.Internal
end
end
