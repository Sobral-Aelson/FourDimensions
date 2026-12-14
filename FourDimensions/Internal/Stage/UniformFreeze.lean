module

public import FourDimensions.Internal.Stage.PrincipalPerturbation

/-! # Uniform selection of nearby frozen Schauder estimates -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff

namespace FourDimensions.Internal

variable {n : ℕ}

attribute [local instance] hessGroup hessSpace

/-- The principal array acts linearly and continuously on the
space of functionals of the full Hessian. -/
def frozenTraceCLM (n : ℕ) : (Fin n → Fin n → ℝ) →L[ℝ] HessOp n :=
  LinearMap.toContinuousLinearMap {
    toFun := frozenTrace
    map_add' := by
      intro a b
      ext D
      simp only [add_apply,frozenTrace_apply,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    map_smul' := by
      intro r a
      ext D
      simp only [smul_apply, frozenTrace_apply, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, Finset.mul_sum,mul_assoc] }

theorem frozenTraceCLM_apply (a : Fin n → Fin n → ℝ) :
    frozenTraceCLM n a = frozenTrace a := rfl

theorem frozenTrace_sub_le (a b : Fin n → Fin n → ℝ) :
    ‖frozenTrace a - frozenTrace b‖ ≤ ‖frozenTraceCLM n‖ * ‖a - b‖ := by
  rw [← frozenTraceCLM_apply,← frozenTraceCLM_apply,← map_sub]
  exact (frozenTraceCLM n).le_opNorm _

/-- All five a priori estimates hold with the same constant for
all shifts and all bounded classical test functions. -/
def FrozenSchauderBound (α : Ioo (0 : ℝ) 1) (b : Fin n → Fin n → ℝ) (K : ℝ) : Prop :=
  ∀ κ : ℝ, 1 ≤ κ → ∀ M : ℝ, 0 ≤ M →
    ∀ f : Rn n → ℝ, ContDiff ℝ 2 f → (∃ B, ∀ x, ‖f x‖ ≤ B) →
      let w := fun x => frozenTrace b (fderiv ℝ (fderiv ℝ f) x) - κ * f x
      (∀ x, ‖w x‖ ≤ M) → (∀ x y, ‖w x - w y‖ ≤ M * dist x y ^ α.val) →
      ScaledJetBounds α κ (K * M) f

private theorem compact_principal_arrays (n : ℕ) (l C : ℝ) :
    IsCompact (closedBall (0 : Fin n → Fin n → ℝ) C ∩
      {a | ∀ ζ : Rn n, l * ‖ζ‖ ^ 2 ≤ ∑ i, ∑ j, (ζ i * ζ j) * a i j}) := by
  apply (isCompact_closedBall _ _).inter_right
  simp only [ofPred_forall]
  exact isClosed_iInter (fun ζ => isClosed_le continuous_const (by fun_prop))

/-- Choose a nearby frozen principal form with a controlled estimate.
Its own constant controls the permitted error, while a common upper
bound works over the entire bounded uniformly positive family. -/
theorem uniform_freeze (n : ℕ) (α : Ioo (0 : ℝ) 1) {l : ℝ} (hl : 0 < l) (C : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ a : Fin n → Fin n → ℝ, ‖a‖ ≤ C →
      (∀ ζ : Rn n, l * ‖ζ‖ ^ 2 ≤ ∑ i, ∑ j, (ζ i * ζ j) * a i j) →
      ∃ (b : Fin n → Fin n → ℝ) (K' : ℝ), 1 ≤ K' ∧ K' ≤ K ∧
        ‖frozenTrace a - frozenTrace b‖ ≤ 1 / (8 * K') ∧ FrozenSchauderBound α b K' := by
  let P := fun S : Set (Fin n → Fin n → ℝ) =>
    ∃ K : ℝ, 1 ≤ K ∧ ∀ a ∈ S,
      ∃ (b : Fin n → Fin n → ℝ) (K' : ℝ), 1 ≤ K' ∧ K' ≤ K ∧
        ‖frozenTrace a - frozenTrace b‖ ≤ 1 / (8 * K') ∧ FrozenSchauderBound α b K'
  have hp : P (closedBall (0 : Fin n → Fin n → ℝ) C ∩
      {a | ∀ ζ : Rn n, l * ‖ζ‖ ^ 2 ≤ ∑ i, ∑ j, (ζ i * ζ j) * a i j}) := by
    refine (compact_principal_arrays n l C).induction_on (p := P)
      ⟨1,le_rfl,fun _ h => False.elim h⟩ ?_ ?_ ?_
    · rintro _ _ hst ⟨K,hK,h⟩
      exact ⟨K,hK,fun a ha => h a (hst ha)⟩
    · rintro _ _ ⟨K,hK,hs⟩ ⟨J,hJ,ht⟩
      refine ⟨max K J,le_max_of_le_left hK,?_⟩
      rintro a (ha | ha)
      · obtain ⟨b,k,hk,hk',h⟩ := hs a ha
        exact ⟨b,k,hk,le_max_of_le_left hk',h⟩
      · obtain ⟨b,k,hk,hk',h⟩ := ht a ha
        exact ⟨b,k,hk,le_max_of_le_right hk',h⟩
    intro b hb
    obtain ⟨k,_,he⟩ := frozen_schauder α b
      (fun ζ hζ => (mul_pos hl (sq_pos_of_pos (norm_pos_iff.mpr hζ))).trans_le (hb.2 ζ))
    let K := max 1 k
    have hK : 1 ≤ K := le_max_left _ _
    have hp := zero_lt_one.trans_le hK
    have hbound : FrozenSchauderBound α b K := by
      intro κ hk M hM f hf hB w hw hd
      exact (he κ hk M hM f hf hB hw hd).mono (zero_le_one.trans hk)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hM)
    let U := (frozenTraceCLM n) ⁻¹' ball (frozenTrace b) (1 / (8 * K))
    have hU : U ∈ 𝓝 b := (frozenTraceCLM n).continuous.continuousAt.preimage_mem_nhds
      (ball_mem_nhds _ (by positivity))
    refine ⟨U,mem_nhdsWithin_of_mem_nhds hU,K,hK,fun a ha => ⟨b,K,hK,le_rfl,?_,hbound⟩⟩
    rw [← dist_eq_norm]
    exact (mem_ball.mp (show frozenTrace a ∈ ball (frozenTrace b) (1 / (8 * K)) from ha)).le
  obtain ⟨K,hK,h⟩ := hp
  exact ⟨K,hK,fun a ha hb => h a ⟨mem_closedBall_zero_iff.mpr ha,hb⟩⟩

end FourDimensions.Internal
end
end
