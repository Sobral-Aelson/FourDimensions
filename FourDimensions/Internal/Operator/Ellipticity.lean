module

public import FourDimensions.Internal.Operator.Support

/-! # Ellipticity from the projected support bound -/

public section
noncomputable section
set_option autoImplicit false
namespace FourDimensions.Internal

/-- The global secant bound gives both trace estimates with the constants of §2. -/
theorem elliptic_of_slope (W : Submodule ℝ Sym) (hw : ∀ Z ∈ W, tr Z = 0)
    (g : ↥(normalSpace W) → ℝ) {κ : ℝ} (hp : 0 < κ) (hk : κ < 1)
    (hg : ∀ x y, g x - g y ≤ κ * supportMax W (↑(x - y) : Sym)) :
    elliptic (fun M => tr M / 4 + g (project W M)) := by
  refine ⟨(1 - κ) / 4, (1 - κ) / 4 + κ, by linarith only [hk],
    le_add_of_nonneg_right hp.le, ?_⟩
  intro M N hn
  have h₁ := hg (project W M) (project W (M + N))
  have h₂ := hg (project W (M + N)) (project W M)
  rw [← map_sub, sub_add_cancel_left] at h₁
  rw [← map_sub, add_sub_cancel_left] at h₂
  obtain ⟨hm, hp'⟩ := support_psd W hw N hn
  rw [support_decompose W hw, tr_neg] at hm
  rw [support_decompose W hw] at hp'
  dsimp only
  rw [tr_add]
  constructor
  · linarith only [h₁, mul_nonpos_of_nonneg_of_nonpos hp.le hm]
  · linarith only [h₂, mul_le_mul_of_nonneg_left hp' hp.le]

end FourDimensions.Internal
end
end
