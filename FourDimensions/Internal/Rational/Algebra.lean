module

public import FourDimensions.Internal.Operator.Matrix
public import FourDimensions.Statements.RationalNoPoles

/-! # Rational functions of the entries of symmetric matrices

All polynomial witnesses use the sixteen original real matrix coordinates.
The denominator conditions are required on the full symmetric subspace,
including its origin.
-/

public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace ContDiff
namespace FourDimensions.Internal

variable {f g : Sym → ℝ}

/-- A constant is a rational function with denominator one. -/
theorem rational_const (c : ℝ) : rational_no_poles (fun _ => c) := by
  exact ⟨MvPolynomial.C c, 1, by simp⟩

/-- Each matrix entry is one of the polynomial indeterminates. -/
theorem rational_entry (i j : Fin 4) : rational_no_poles (fun M => M.val (i,j)) := by
  exact ⟨MvPolynomial.X (i,j), 1, by simp⟩

/-- Addition preserves the nonvanishing denominator property. -/
theorem rational_add (hf : rational_no_poles f) (hg : rational_no_poles g) :
    rational_no_poles (fun M => f M + g M) := by
  obtain ⟨P, Q, h⟩ := hf
  obtain ⟨R, S, k⟩ := hg
  refine ⟨P * S + Q * R, Q * S, fun M => ?_⟩
  dsimp only
  rw [(h M).2, (k M).2, map_add, map_mul, map_mul, map_mul]
  exact ⟨mul_ne_zero (h M).1 (k M).1, div_add_div _ _ (h M).1 (k M).1⟩

/-- Multiplication preserves the nonvanishing denominator property. -/
theorem rational_mul (hf : rational_no_poles f) (hg : rational_no_poles g) :
    rational_no_poles (fun M => f M * g M) := by
  obtain ⟨P, Q, h⟩ := hf
  obtain ⟨R, S, k⟩ := hg
  refine ⟨P * R, Q * S, fun M => ?_⟩
  dsimp only
  rw [(h M).2, (k M).2, map_mul, map_mul]
  exact ⟨mul_ne_zero (h M).1 (k M).1, div_mul_div_comm _ _ _ _⟩

/-- Negation leaves the original denominator unchanged. -/
theorem rational_neg (hf : rational_no_poles f) :
    rational_no_poles (fun M => -f M) := by
  obtain ⟨P, Q, h⟩ := hf
  exact ⟨-P, Q, fun M => ⟨(h M).1, by simp only [(h M).2, map_neg, neg_div]⟩⟩

/-- Subtraction preserves rationality without poles. -/
theorem rational_sub (hf : rational_no_poles f) (hg : rational_no_poles g) :
    rational_no_poles (fun M => f M - g M) := by
  simpa only [sub_eq_add_neg] using rational_add hf (rational_neg hg)

/-- The reciprocal is allowed when the original function is nowhere zero. -/
theorem rational_inv (hf : rational_no_poles f) (h0 : ∀ M, f M ≠ 0) :
    rational_no_poles (fun M => (f M)⁻¹) := by
  obtain ⟨P, Q, h⟩ := hf
  refine ⟨Q, P, fun M => ⟨?_, ?_⟩⟩
  · intro he
    exact h0 M (by rw [(h M).2, he, zero_div])
  · simp only [(h M).2, inv_div]

/-- Division by a nonvanishing rational function introduces no pole. -/
theorem rational_div (hf : rational_no_poles f) (hg : rational_no_poles g) (h0 : ∀ M, g M ≠ 0) :
    rational_no_poles (fun M => f M / g M) := by
  simpa only [div_eq_mul_inv] using rational_mul hf (rational_inv hg h0)

/-- Nonnegative integer powers preserve rationality without poles. -/
theorem rational_pow (hf : rational_no_poles f) (n : ℕ) :
    rational_no_poles (fun M => f M ^ n) := by
  obtain ⟨P, Q, h⟩ := hf
  refine ⟨P ^ n, Q ^ n, fun M => ?_⟩
  dsimp only
  rw [(h M).2, div_pow, map_pow, map_pow]
  exact ⟨pow_ne_zero n (h M).1, rfl⟩

/-- Finite sums of rational functions are allowed even for an empty index set. -/
theorem rational_sum {ι : Type*} (s : Finset ι) {u : ι → Sym → ℝ}
    (hu : ∀ i ∈ s, rational_no_poles (u i)) :
    rational_no_poles (fun M => ∑ i ∈ s, u i M) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rational_const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact rational_add (hu i (Finset.mem_insert_self i s))
      (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

/-- Substitution of rational functions into any real multivariate polynomial. -/
theorem rational_eval {ι : Type*} (p : MvPolynomial ι ℝ) {u : ι → Sym → ℝ}
    (hu : ∀ i, rational_no_poles (u i)) :
    rational_no_poles (fun M => MvPolynomial.eval (fun i => u i M) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using rational_const c
  | add p q hp hq => simpa only [map_add] using rational_add hp hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using rational_mul hp (hu i)

/-- Every linear functional on the symmetric subspace is a polynomial
in the original entries, by the Frobenius representation. -/
theorem rational_linear (l : Sym →L[ℝ] ℝ) : rational_no_poles l := by
  let A := (InnerProductSpace.toDual ℝ Sym).symm l
  have he : ⇑l = fun M : Sym => ∑ i : Fin 4, ∑ j : Fin 4, A.val (i,j) * M.val (i,j) := by
    funext M
    exact (InnerProductSpace.toDual_symm_apply (y := l) (x := M)).symm.trans (inner_entries A M)
  rw [he]
  exact rational_sum _ fun i _ => rational_sum _ fun j _ =>
    rational_mul (rational_const _) (rational_entry i j)

/-- Squared norms of linear images are polynomial in the matrix entries. -/
theorem rational_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : Sym →L[ℝ] E) :
    rational_no_poles (fun M => ‖A M‖ ^ 2) := by
  let b := stdOrthonormalBasis ℝ E
  simp_rw [← b.sum_sq_inner_right]
  exact rational_sum _ fun i _ => rational_pow (rational_linear ((innerSL ℝ (b i)).comp A)) 2

/-- Every pole-free rational operator as defined here is smooth. -/
theorem rational_smooth (hf : rational_no_poles f) : ContDiff ℝ ∞ f := by
  obtain ⟨P, Q, h⟩ := hf
  have hpoly (p : MvPolynomial (Fin 4 × Fin 4) ℝ) :
      ContDiff ℝ ∞ (fun M : Sym => MvPolynomial.eval M.val.ofLp p) := by
    induction p using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.eval_C]; exact contDiff_const
    | add p q hp hq => simpa only [map_add] using hp.add hq
    | mul_X p i hp =>
      have hi : ContDiff ℝ ∞ (fun M : Sym => M.val i) :=
        contDiff_euclidean.mp (symmetric.subtypeL.contDiff) i
      simpa only [map_mul, MvPolynomial.eval_X] using hp.mul hi
  rw [funext fun M => (h M).2]
  exact (hpoly P).div (hpoly Q) (fun M => (h M).1)

end FourDimensions.Internal
end
end
