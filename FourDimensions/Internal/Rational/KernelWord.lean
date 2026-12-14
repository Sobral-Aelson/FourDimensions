module

public import FourDimensions.Internal.Rational.KernelDerivative
public import FourDimensions.Internal.Rational.KernelChord

/-! # Mixed rotation derivatives of the marked polynomial approximation

For every order `j`, a uniform bound through order `j + 1` on the input
gives an error at most eight times that bound times the first moment, for
all mixed rotation derivatives through order `j`. The generators range
over the skew maps of operator norm at most one.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A mixed derivative, with the outermost generator first. -/
def rotationWord (l : List (E →L[ℝ] E)) (f : E → ℝ) : E → ℝ :=
  l.foldr rotationDerivative f

theorem rotationWord_nil (f : E → ℝ) : rotationWord [] f = f := rfl

theorem rotationWord_cons (A : E →L[ℝ] E) (l : List (E →L[ℝ] E)) (f : E → ℝ) :
    rotationWord (A :: l) f = rotationDerivative A (rotationWord l f) := rfl

/-- A uniform spherical derivative bound up to and including order `j`. -/
def RotationBound (j : ℕ) (f : E → ℝ) (C : ℝ) : Prop :=
  ∀ l : List (E →L[ℝ] E), l.length ≤ j →
    (∀ A ∈ l, (∀ z, ⟪z, A z⟫ = 0) ∧ ‖A‖ ≤ 1) →
    ∀ x : E, ‖x‖ = 1 → |rotationWord l f x| ≤ C

/-- Mixed differentiation costs one order of regularity per generator. -/
theorem rotationWord_contDiff {f : E → ℝ} {k : ℕ} (hf : ContDiff ℝ k f)
    (l : List (E →L[ℝ] E)) {m : ℕ} (hm : m + l.length ≤ k) :
    ContDiff ℝ m (rotationWord l f) := by
  induction l generalizing m with
  | nil =>
    rw [rotationWord_nil]
    exact hf.of_le (Nat.cast_le.mpr (by simpa using hm))
  | cons A l ih =>
    rw [rotationWord_cons]
    apply rotationDerivative_contDiff A (ih (m := m + 1) (by simp only [List.length_cons] at hm; omega))
    simp

/-- Words distribute over subtraction of sufficiently smooth ambient representatives. -/
theorem rotationWord_sub {f q : E → ℝ} {k : ℕ} (hf : ContDiff ℝ k f)
    (hq : ContDiff ℝ k q) (l : List (E →L[ℝ] E)) (hl : l.length ≤ k) :
    rotationWord l (q - f) = rotationWord l q - rotationWord l f := by
  induction l with
  | nil => rfl
  | cons A l ih =>
    simp only [List.length_cons] at hl
    have hq' := (rotationWord_contDiff hq l (m := 1) (by omega)).differentiable (by simp)
    have hf' := (rotationWord_contDiff hf l (m := 1) (by omega)).differentiable (by simp)
    rw [rotationWord_cons, rotationWord_cons, rotationWord_cons, ih (by omega)]
    funext x
    rw [rotationDerivative, fderiv_sub (hq' x) (hf' x)]
    rfl

/-- One extra rotation derivative controls the variation of any lower word. -/
theorem rotationWord_lipschitz {f : E → ℝ} {j : ℕ} (hf : ContDiff ℝ (↑(j + 1) : ℕ∞ω) f)
    {C : ℝ} (hC : 0 ≤ C) (hb : RotationBound (j + 1) f C)
    (l : List (E →L[ℝ] E)) (hl : l.length ≤ j)
    (hA : ∀ A ∈ l, (∀ z, ⟪z, A z⟫ = 0) ∧ ‖A‖ ≤ 1) (x y : ↥(sphere (0 : E) 1)) :
    |rotationWord l f x.val - rotationWord l f y.val| ≤ 4 * C * dist x y := by
  apply rotation_lipschitz
    ((rotationWord_contDiff hf l (m := 1) (by omega)).differentiable (by simp)) hC
    (hb l (by omega) hA) _ x y
  intro u hu A hs hm
  exact hb (A :: l) (by simpa using hl)
    (by simpa only [List.forall_mem_cons] using And.intro (And.intro hs hm) hA) u hu

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Every nonempty word removes the marked-point constant and commutes
with spherical averaging. The empty word retains the constant. -/
theorem rotationWord_average {f q : E → ℝ} {k : ℕ} (hf : ContDiff ℝ k f)
    (hq : ContDiff ℝ k q) {n : ℕ} {c : ℝ}
    (he : ∀ x : ↥(sphere (0 : E) 1), q x.val =
      sphereAverage (volume : Measure E).toSphere n (fun y => f y.val) x + c)
    (l : List (E →L[ℝ] E)) (hl : l.length ≤ k)
    (hA : ∀ A ∈ l, ∀ z, ⟪z, A z⟫ = 0) (x : ↥(sphere (0 : E) 1)) :
    rotationWord l q x.val = sphereAverage (volume : Measure E).toSphere n
      (fun y => rotationWord l f y.val) x + (if l.isEmpty then c else 0) := by
  induction l generalizing x with
  | nil => exact he x
  | cons A l ih =>
    simp only [List.length_cons] at hl
    rw [List.forall_mem_cons] at hA
    have hf' : ContDiff ℝ 1 (rotationWord l f) := by
      simpa using rotationWord_contDiff hf l (m := 1) (by omega)
    have hq' := (rotationWord_contDiff hq l (m := 1) (by omega)).differentiable (by simp)
    simp only [rotationWord_cons, List.isEmpty_cons, Bool.false_eq_true, ite_false, add_zero]
    exact rotationDerivative_average hA.1 hf' hq' (ih (by omega) hA.2) x

/-- The quantitative polynomial approximation estimate in rotation derivatives.
For the uses in Proposition 6.1 take `j = 1` or `j = 3`. -/
theorem markedAverage_rotationBound {f q : E → ℝ} {j : ℕ}
    (hf : ContDiff ℝ (↑(j + 1) : ℕ∞ω) f) (hq : ContDiff ℝ j q)
    {C : ℝ} (hC : 0 ≤ C) (hb : RotationBound (j + 1) f C)
    (o : ↥(sphere (0 : E) 1)) (ho : f o.val = 0) {n : ℕ}
    (he : ∀ x : ↥(sphere (0 : E) 1), q x.val =
      markedAverage (volume : Measure E).toSphere n o (fun y => f y.val) x) :
    RotationBound j (q - f) (8 * C * kernelDelta (volume : Measure E).toSphere n) := by
  intro l hl hA u hu
  let x : ↥(sphere (0 : E) 1) := ⟨u, by simp [hu]⟩
  let μ := (volume : Measure E).toSphere
  have hd := rotationWord_lipschitz hf hC hb l hl hA
  have hfj : ContDiff ℝ j f := hf.of_le (Nat.cast_le.mpr (Nat.le_succ j))
  rw [rotationWord_sub hfj hq l hl, Pi.sub_apply]
  cases l with
  | nil =>
    have ht := markedAverage_bound μ n o (by positivity : 0 ≤ 4 * C) hd ho x
    rw [← mul_assoc, show (2 : ℝ) * 4 = 8 by norm_num] at ht
    change |q x.val - f x.val| ≤ _
    rw [he]
    exact ht
  | cons A l =>
    have he' (z : ↥(sphere (0 : E) 1)) : q z.val = sphereAverage μ n (fun y => f y.val) z +
        -sphereAverage μ n (fun y => f y.val) o := by
      rw [he, markedAverage, sub_eq_add_neg]
    have hw := rotationWord_average hfj hq he' (A :: l) hl (fun B h => (hA B h).1) x
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, add_zero] at hw
    change |rotationWord (A :: l) q x.val - rotationWord (A :: l) f x.val| ≤ _
    rw [hw]
    apply (sphereAverage_bound μ n (by positivity : 0 ≤ 4 * C) hd x).trans
    exact mul_le_mul_of_nonneg_right (by linarith) (kernelDelta_nonneg μ n)

end FourDimensions.Internal
end
end
