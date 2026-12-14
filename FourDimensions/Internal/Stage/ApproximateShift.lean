module

public import FourDimensions.Internal.Stage.FieldShift
import FourDimensions.Internal.Stage.LocalHolder

/-! # Correction of a shifted approximate inverse in the Hölder norm -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold NNReal

namespace FourDimensions.Internal

universe u

variable {n : ℕ} {X : Type u} [MetricSpace X]
  {α : Ioo (0 : ℝ) 1} {k : ℝ≥0}

attribute [local instance] Metric.Sigma.metricSpace arrayModule holderModule


/-- The correction equation has a solution for every target. Neither
the proposed inverse nor its residual has to be linear. -/
theorem holder_sub_surjective {E : HolderSpace α X ℝ → HolderSpace α X ℝ}
    (he : ContractingWith k E) : Function.Surjective (fun w => w - E w) := by
  intro v
  let T := fun w => v + E w
  have ht : ContractingWith k T := by
    refine ⟨he.1,LipschitzWith.of_dist_le_mul (fun w z => ?_)⟩
    rw [show T w = v + E w from rfl, show T z = v + E z from rfl,dist_add_left]
    exact he.dist_le_mul w z
  exact ⟨ht.fixedPoint T,sub_eq_iff_eq_add.mpr ht.fixedPoint_isFixedPt.symm⟩

/-- Pointwise estimates on a residual acting on pairs of data. The
same factor bounds both values and two-point Hölder differences. -/
def HolderError (k : ℝ≥0) (e : HolderSpace α X ℝ → X → ℝ) : Prop :=
  (∀ x, e 0 x = 0) ∧
  ∀ w z, (∀ x, ‖e w x - e z x‖ ≤ k * ‖w - z‖) ∧
    ∀ x y, ‖(e w x - e z x) - (e w y - e z y)‖ ≤ k * ‖w - z‖ * dist x y ^ α.val

/-- The pointwise conditions realize an honest contractive map into
the same Banach space, including the normalized difference coordinate. -/
theorem HolderError.contracting {e : HolderSpace α X ℝ → X → ℝ}
    (he : HolderError k e) (hk : k < 1) :
    ∃ E : HolderSpace α X ℝ → HolderSpace α X ℝ, ContractingWith k E ∧
      ∀ w x, holderEval α ℝ x (E w) = e w x := by
  have hpair (w z : HolderSpace α X ℝ) :
      ∃ u : HolderSpace α X ℝ, ‖u‖ ≤ k * ‖w - z‖ ∧
        ∀ x, holderEval α ℝ x u = e w x - e z x :=
    (holderSpace_ball (α := α) (fun x => e w x - e z x)
      (mul_nonneg k.coe_nonneg (norm_nonneg _))).mpr (he.2 w z)
  have hw (w : HolderSpace α X ℝ) : ∃ u : HolderSpace α X ℝ,
      ∀ x, holderEval α ℝ x u = e w x := by
    obtain ⟨u,_,hu⟩ := hpair w 0
    exact ⟨u,fun x => by rw [hu,he.1,sub_zero]⟩
  choose E hE using hw
  refine ⟨E,⟨hk,LipschitzWith.of_dist_le_mul (fun w z => ?_)⟩,hE⟩
  obtain ⟨u,hb,hu⟩ := hpair w z
  have h : E w - E z = u := by
    apply holderEval_ext
    intro x
    rw [map_sub,hE,hE,hu]
  rw [dist_eq_norm,dist_eq_norm,h]
  exact hb

/-- For additive residuals it suffices to bound each datum separately. -/
theorem HolderError.of_sub {e : HolderSpace α X ℝ → X → ℝ}
    (hsub : ∀ w z x, e (w - z) x = e w x - e z x)
    (hb : ∀ w x, ‖e w x‖ ≤ k * ‖w‖)
    (hd : ∀ w x y, ‖e w x - e w y‖ ≤ k * ‖w‖ * dist x y ^ α.val) : HolderError k e := by
  refine ⟨fun x => ?_,fun w z => ⟨fun x => ?_,fun x y => ?_⟩⟩
  · simpa only [sub_self] using hsub 0 0 x
  · rw [← hsub]
    exact hb _ _
  · rw [← hsub,← hsub]
    exact hd _ _ _

/-- A finite family of patch errors contributes the sum of its
individual Hölder constants, uniformly over all pairs of data. -/
theorem HolderError.sum {ι : Type*} (s : Finset ι) (k : ι → ℝ≥0)
    (e : ι → HolderSpace α X ℝ → X → ℝ)
    (h : ∀ i ∈ s, HolderError (k i) (e i)) :
    HolderError (∑ i ∈ s, k i) (fun w x => ∑ i ∈ s, e i w x) := by
  refine ⟨fun x => Finset.sum_eq_zero (fun i hi => (h i hi).1 x),
    fun w z => ⟨fun x => ?_,fun x y => ?_⟩⟩
  · rw [← Finset.sum_sub_distrib, NNReal.coe_sum, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ((h i hi).2 w z).1 x)
  · simp only [← Finset.sum_sub_distrib,NNReal.coe_sum,Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ((h i hi).2 w z).2 x y)

variable [ChartedSpace (Rn n) X] [IsManifold 𝓘(ℝ, Rn n) ∞ X]

/-- It suffices to build one approximate right inverse per shifted
equation whose residual is a strict contraction on the data space. -/
def ApproximateShift (n : ℕ) (X : Type u) [MetricSpace X] [ChartedSpace (Rn n) X]
    [IsManifold 𝓘(ℝ, Rn n) ∞ X] : Prop :=
  ∀ (α : Ioo (0 : ℝ) 1) (F : Sym → ℝ) (H : Field2 n X → X → Sym) (h : Field2 n X),
    ContDiff ℝ ∞ F → ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, Sym) ∞ (H h) → ellipticCharts F H h →
    ∃ κ : ℝ, 0 < κ ∧ ∃ (R : HolderSpace α X ℝ → Field2 n X)
      (E : HolderSpace α X ℝ → HolderSpace α X ℝ) (k : ℝ≥0),
      ContractingWith k E ∧ (∀ w, ChartHolder α (R w)) ∧
      ∀ w x, linearized F H h (R w) x -
        (R w).val x * linearized F H h (fieldConst n X 1) x - κ * (R w).val x =
          holderEval α ℝ x (w - E w)

/-- The fixed point corrects the datum before the approximate solver
is applied. One shift works for all data and graph realizations. -/
theorem shiftedSolvability_of_approximate [CompactSpace X] (hm : chart_metric (n := n) (X := X))
    (hs : ApproximateShift n X) : ShiftedSolvability n X := by
  apply (shiftedSolvability_iff_field hm).mpr
  intro α F H h hF hh he
  obtain ⟨κ,hκ,R,E,k,hE,hR,hsolve⟩ := hs α F H h hF hh he
  refine ⟨κ,hκ,?_⟩
  rintro w ⟨C,hC,hw⟩
  obtain ⟨v,hv⟩ := exists_holder_of_local α w
    (fun _ => ⟨univ,univ_mem,C,hC,fun x _ y _ => hw x y⟩)
  obtain ⟨z,hz⟩ := holder_sub_surjective hE v
  change z - E z = v at hz
  refine ⟨R z,hR z,fun x => ?_⟩
  rw [hsolve,hz,hv]

end FourDimensions.Internal
end
end
