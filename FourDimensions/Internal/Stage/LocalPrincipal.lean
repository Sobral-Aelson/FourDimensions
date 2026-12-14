module

public import FourDimensions.Internal.Stage.PrincipalPerturbation
import FourDimensions.Internal.Stage.SmallExtension

/-! # Local inverses with variable principal coefficients -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff NNReal

namespace FourDimensions.Internal

variable {n : ℕ} {α : Ioo (0 : ℝ) 1}
attribute [local instance] arrayModule holderModule



attribute [local instance] hessGroup hessSpace

/-- The same neighborhood and estimate hold for every κ ≥ 1.
The equation only uses coefficients on that neighborhood, whereas
each output field and all its bounds are global on Euclidean space. -/
theorem local_principal_inverse (α : Ioo (0 : ℝ) 1) {A : Rn n → HessOp n} {x : Rn n}
    (hA : ContDiffAt ℝ 1 A x) (a : Fin n → Fin n → ℝ)
    (he : A x = frozenTrace a)
    (ha : ∀ ζ : Rn n, ζ ≠ 0 → 0 < ∑ i, ∑ j, (ζ i * ζ j) * a i j) :
    ∃ U ∈ 𝓝 x, ∃ K : ℝ, 0 ≤ K ∧ ∀ κ : ℝ, 1 ≤ κ →
    ∃ R : HolderSpace α (Rn n) ℝ → Rn n → ℝ,
      (∀ w z, R (w-z) = R w - R z) ∧
      ∀ w, ContDiff ℝ 2 (R w) ∧ ScaledJetBounds α κ (K * ‖w‖) (R w) ∧
        ∀ y ∈ U, A y (fderiv ℝ (fderiv ℝ (R w)) y) - κ * R w y = holderEval α ℝ y w := by
  obtain ⟨K,hK,hR⟩ := frozen_inverse α a ha
  obtain ⟨δ,hδ,hp⟩ := hR.perturb hK
  obtain ⟨B,hB,hb,hb'⟩ := small_holder_extension (V := HessOp n) hA.neg α hδ
  have heq : ∀ᶠ y in 𝓝 x, frozenTrace a - B y = A y := by
    filter_upwards [hB] with y hy
    rw [hy,he]
    abel
  refine ⟨{y | frozenTrace a - B y = A y},heq,2*K,by positivity,fun κ hk => ?_⟩
  obtain ⟨R,hs,hr⟩ := hp B hb hb' κ hk
  refine ⟨R,hs,fun w => ⟨(hr w).1,(hr w).2.1,fun y hy => ?_⟩⟩
  rw [← show frozenTrace a - B y = A y from hy]
  exact (hr w).2.2 y

end FourDimensions.Internal
end
end
