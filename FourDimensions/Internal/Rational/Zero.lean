module

public import FourDimensions.Internal.Rational.Composition
public import FourDimensions.Statements.Field2
public import FourDimensions.Statements.HolderPatch

/-! # The trace-free branch of Proposition 6.1 -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

open scoped Manifold

/-- The unscaled trace is the operator in the empty case. -/
theorem elliptic_trace : elliptic tr := by
  refine ⟨1, 1, one_pos, le_rfl, fun M N _ => ?_⟩
  simp [tr_add]

/-- The unchanged profile meets every positive patch tolerance. -/
theorem holder_patch_zero {n : ℕ} (α : Ioo (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ)
    (K : Set (Rn n)) : holder_patch α δ K (fun _ => 0) := by
  have he (j : ℕ) (x : Rn n) :
      iteratedFDeriv ℝ j (fun _ : Rn n => (0 : ℝ)) x = 0 := by
    simp
  refine ⟨fun _ _ => contDiffAt_const, fun j _ x _ => ?_, fun x _ y _ => ?_⟩
  · rw [he, norm_zero]
    exact hδ.le
  · rw [he, he, sub_zero, norm_zero]
    positivity

/-- Proposition 6.1 on a trace-free initial image. For an empty manifold
the image condition holds by elimination and no choice of a basepoint is needed. -/
theorem perturbation_trace_free {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Rn n) X]
    [IsManifold 𝓘(ℝ, Rn n) ∞ X] (W : Submodule ℝ Sym)
    (H : Field2 n X → X → Sym) (h₀ : Field2 n X)
    (hw : ∀ Z ∈ W, tr Z = 0) (hh : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) ∞ h₀.val)
    (ht : ∀ p : X, tr (H h₀ p) = 0)
    (α : Ioo (0 : ℝ) 1) (S : Set (OpenPartialHomeomorph X (Rn n) × Set (Rn n)))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (h : Field2 n X) (Gstar : Sym → ℝ),
      ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) ∞ h.val ∧
      (∀ t ∈ S, holder_patch α δ t.2 (fun y => h.val (t.1.symm y) - h₀.val (t.1.symm y))) ∧
      elliptic Gstar ∧ rational_no_poles Gstar ∧ Gstar 0 = 0 ∧
      ∀ p : X, ∀ Z ∈ W, Gstar (H h p + Z) = 0 := by
  have hr : rational_no_poles tr := rational_linear trCLM
  refine ⟨h₀, tr, hh, ?_, elliptic_trace, hr, tr_zero, ?_⟩
  · intro t _
    simp only [sub_self]
    exact holder_patch_zero α hδ t.2
  · intro p Z hz
    simp only [tr_add, ht, hw Z hz, add_zero]

end FourDimensions.Internal
end
end

