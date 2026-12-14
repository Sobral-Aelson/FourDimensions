module

public import FourDimensions.Internal.Stage.LiftedField
import FourDimensions.Internal.Stage.PatchCommutator
import FourDimensions.Internal.Stage.ChartTransport
import FourDimensions.Internal.Stage.InteriorCutoffJet

/-! # The localized solution and its error -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff Manifold NNReal

namespace FourDimensions.Internal

universe u
variable {n : ℕ} {X : Type u} [MetricSpace X] [ChartedSpace (Rn n) X]
  [IsManifold 𝓘(ℝ, Rn n) ∞ X] {α : Ioo (0 : ℝ) 1}
  {F : Sym → ℝ} {H : Field2 n X → X → Sym} {h : Field2 n X}

attribute [local instance] arrayModule holderModule


variable {e : OpenPartialHomeomorph X (Rn n)} {χ : Rn n → ℝ} {ψ : X → ℝ}
  {L : Rn n → HessOp n} {d : Rn n → (Rn n →L[ℝ] ℝ) →L[ℝ] ℝ}

attribute [local instance] hessGroup hessSpace


/-- Terms left by localization, including the first-order drift. -/
def patchResidual (L : Rn n → HessOp n) (d : Rn n → (Rn n →L[ℝ] ℝ) →L[ℝ] ℝ)
    (χ f : Rn n → ℝ) (y : Rn n) :=
  χ y * L y (fderiv ℝ (fderiv ℝ f) y) -
    L y (fderiv ℝ (fderiv ℝ (χ * f)) y) - d y (fderiv ℝ (χ * f) y)

theorem patchResidual_sub (L : Rn n → HessOp n) (d : Rn n → (Rn n →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hχ : ContDiff ℝ ∞ χ) {f g : Rn n → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (y : Rn n) :
    patchResidual L d χ (f-g) y = patchResidual L d χ f y - patchResidual L d χ g y := by
  have h₂ : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hf' : ContDiff ℝ 2 (χ * f) := h₂.mul hf
  have hg' : ContDiff ℝ 2 (χ * g) := h₂.mul hg
  unfold patchResidual
  rw [mul_sub χ, diff_hessian hf hg, diff_hessian hf' hg',
    fderiv_sub (hf'.differentiable (by simp) y) (hg'.differentiable (by simp) y),
    map_sub (L y),map_sub (L y),map_sub (d y)]
  ring

theorem cut_field (he : e ∈ atlas (Rn n) X) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ e.target)
    {κ M : ℝ} {f : Rn n → ℝ} (hf : ContDiff ℝ 2 f) (hb : ScaledJetBounds α κ M f) :
    ∃ g : Field2 n X, g.val = chartPull e (χ * f) ∧ ChartHolder α g := by
  have hh (y) : LocalPower α (fderiv ℝ (fderiv ℝ f)) y := by
    have hM := (norm_nonneg (fderiv ℝ (fderiv ℝ f) y)).trans (hb.2.2.2.1 y)
    exact ⟨univ,univ_mem,M,hM,fun a _ b _ => by
      rw [← dist_eq_norm a b]
      exact hb.2.2.2.2 a b⟩
  have h := chartPull_support hc.isCompact hs (tsupport_mul_subset_left (f := χ) (g := f))
  exact chartPull_regular he h ((hχ.of_le (by simp)).mul hf)
    (fun y => cutoff_hessian_holder hχ hf.contDiffAt (hh y))

/-- A chart solution cancels the prescribed right-hand side on its
support. Outside the chart the extended field vanishes on a neighborhood. -/
theorem cut_field_equation (hc : ellipticCharts F H h)
    (hχ : HasCompactSupport χ) (hs : tsupport χ ⊆ e.target)
    (hψ : tsupport ψ ⊆ e.source) (hone : ∀ x ∈ tsupport ψ, χ (e x) = 1)
    (hcoord : ∀ g : Field2 n X, ∀ y ∈ e.target, linearized F H h g (e.symm y) -
        g.val (e.symm y) * linearized F H h (fieldConst n X 1) (e.symm y) =
        L y (fderiv ℝ (fderiv ℝ (g.val ∘ e.symm)) y) + d y (fderiv ℝ (g.val ∘ e.symm) y))
    {w : HolderSpace α X ℝ} {κ : ℝ} {f : Rn n → ℝ}
    (hsol : ∀ y ∈ tsupport χ,
      L y (fderiv ℝ (fderiv ℝ f) y) - κ * f y =
        chartPull e.symm (fun p => ψ p * holderEval α ℝ p w) y)
    {g : Field2 n X} (hg : g.val = chartPull e (χ * f)) (p : X) :
    shiftAction F H h κ g p =
      ψ p * holderEval α ℝ p w - chartPull e (patchResidual L d χ f) p := by
  by_cases hp : p ∈ e.source
  · have hy := e.map_source hp
    have heq : g.val ∘ e.symm =ᶠ[𝓝 (e p)] (χ * f) := hg ▸ chartPull_coordinates e _ hy
    have h₀ := hcoord g _ hy
    rw [e.left_inv hp, heq.fderiv_eq,heq.fderiv.fderiv_eq] at h₀
    have hl : χ (e p) * (L (e p) (fderiv ℝ (fderiv ℝ f) (e p)) - κ * f (e p)) =
        ψ p * holderEval α ℝ p w := by
      by_cases ht : p ∈ tsupport ψ
      · have hχp : e p ∈ tsupport χ := subset_closure (show χ (e p) ≠ 0 by rw [hone _ ht]; exact one_ne_zero)
        rw [hsol _ hχp,chartPull_of_mem e.symm _ hy,e.left_inv hp,hone p ht,one_mul]
      rw [image_eq_zero_of_notMem_tsupport ht,zero_mul]
      by_cases hv : e p ∈ tsupport χ
      · rw [hsol _ hv,chartPull_of_mem e.symm _ hy,e.left_inv hp,image_eq_zero_of_notMem_tsupport ht,
          zero_mul,mul_zero]
      rw [image_eq_zero_of_notMem_tsupport hv,zero_mul]
    unfold shiftAction
    rw [h₀,hg,chartPull_of_mem e _ hp,Pi.mul_apply,← hl,chartPull_of_mem e _ hp]
    unfold patchResidual
    ring
  · have h0 : p ∉ tsupport g.val := by
      rw [hg]
      exact mt (@chartPull_support _ _ _ _ _ _ hχ.isCompact hs
        (tsupport_mul_subset_left (f := χ) (g := f)) p) hp
    rw [shiftAction_zero hc h0,chartPull_of_notMem _ _ hp,
      image_eq_zero_of_notMem_tsupport (mt (@hψ p) hp),zero_mul,sub_zero]

end FourDimensions.Internal
end
end
