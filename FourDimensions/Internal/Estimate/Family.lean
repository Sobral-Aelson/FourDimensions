module

public import FourDimensions.Internal.Estimate.HessianConvention

/-! # Spatial Hessians of jointly smooth families -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem spatial_derivative {F : P → Rn 4 → ℝ} {p : P} {x : Rn 4} {n : ℕ}
    (hf : ContDiffAt ℝ (n + 1) (Function.uncurry F) (p,x)) :
    ContDiffAt ℝ n (fun y : P × Rn 4 => fderiv ℝ (F y.1) y.2) (p,x) := by
  have h : ContDiffAt ℝ (n + 1) (Function.uncurry
      (fun y : P × Rn 4 => F y.1)) ((p,x),x) :=
    hf.comp (g := Function.uncurry F) ((p,x),x)
      (show ContDiffAt ℝ (n + 1) (fun y : (P × Rn 4) × Rn 4 => (y.1.1,y.2))
        ((p,x),x) by fun_prop)
  exact h.fderiv (g := Prod.snd) contDiffAt_snd le_rfl

/-- Regularity in the parameter and evaluation point survives taking the
spatial diagonal Hessian, with two fewer derivatives. -/
theorem family_diagH {F : P → Rn 4 → ℝ} {p : P} {x : Rn 4} (n : ℕ)
    (hf : ContDiffAt ℝ ((n:WithTop ℕ∞) + 1 + 1) (Function.uncurry F) (p,x))
    (v : Rn 4) :
    ContDiffAt ℝ n (Function.uncurry fun q y => diagH (F q) y v) (p,x) := by
  have h₁ := spatial_derivative (n := n + 1) (F := F) (by simpa using hf)
  have h₂ : ContDiffAt ℝ (n + 1) (Function.uncurry
      (fun y : P × Rn 4 => fderiv ℝ (F y.1))) ((p,x),x) :=
    h₁.comp (g := fun y : P × Rn 4 => fderiv ℝ (F y.1) y.2) ((p,x),x)
      (show ContDiffAt ℝ (n + 1) (fun y : (P × Rn 4) × Rn 4 => (y.1.1,y.2))
        ((p,x),x) by fun_prop)
  have h := h₂.fderiv (g := Prod.snd) (m := n) contDiffAt_snd le_rfl
  exact (h.clm_apply contDiffAt_const).clm_apply contDiffAt_const

/-- Hessians agree at points with an entire neighbourhood of agreement. -/
theorem diagH_congr {f g : Rn 4 → ℝ} {x : Rn 4} (h : f =ᶠ[𝓝 x] g) (v : Rn 4) :
    diagH f x v = diagH g x v := by
  rw [diagH, diagH, (h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]

theorem diagH_smul_test (f : Rn 4 → ℝ) (x v : Rn 4) (c : ℝ) :
    diagH f x (c • v) = c ^ 2 * diagH f x v := by
  simp only [diagH, map_smul, smul_apply, smul_eq_mul]
  ring

end FourDimensions.Internal
end
end

