module

public import FourDimensions.Internal.Rational.Jets
public import FourDimensions.Internal.Rational.ChartLimits

/-! # Convergence in the coordinate Hölder norms -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

open scoped Manifold

variable {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Rn n) X]
    [IsManifold 𝓘(ℝ, Rn n) ∞ X] {α : Ioo (0 : ℝ) 1}
    {S : Set (OpenPartialHomeomorph X (Rn n) × Set (Rn n))}

attribute [local instance] Metric.Sigma.metricSpace arrayModule holderModule

/-- Norm convergence implies uniform convergence of values. -/
theorem holder_uniform {D E : Type*} [MetricSpace D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → HolderSpace α D E} {v : HolderSpace α D E}
    (h : Tendsto u atTop (𝓝 v)) :
    TendstoUniformly (fun i x => holderEval α E x (u i)) (fun x => holderEval α E x v) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with i hi
  intro x
  rw [dist_eq_norm, ← map_sub]
  rw [dist_comm,dist_eq_norm] at hi
  exact (holderEval_bound (v - u i) x).trans_lt hi

/-- Uniform convergence in one chart of the two derivatives in the norm. -/
theorem jet_uniform {z : ℕ → JetArray α S} {w : JetArray α S}
    {f : ℕ → Field2 n X} (hf : ∀ i, matchesJets (z i) (f i))
    (hz : Tendsto z atTop (𝓝 w)) (t : ↥S) :
    ∃ A B, TendstoUniformlyOn (fun i => fderiv ℝ ((f i).val ∘ t.val.1.symm)) A atTop t.val.2 ∧
      TendstoUniformlyOn (fun i => fderiv ℝ (fderiv ℝ ((f i).val ∘ t.val.1.symm))) B
        atTop t.val.2 ∧
      ∀ y : ↥t.val.2, holderEval α (JetPair n) (⟨t,y⟩ : ChartSites S) w.2 = (A y.val,B y.val) := by
  classical
  let g : Rn n → JetPair n := fun y => if hy : y ∈ t.val.2 then
    holderEval α (JetPair n) (⟨t,⟨y,hy⟩⟩ : ChartSites S) w.2 else 0
  have h₂ : Tendsto (fun i => (z i).2) atTop (𝓝 w.2) := (continuous_snd.tendsto w).comp hz
  have hu := holder_uniform h₂
  have h (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, ∀ y ∈ t.val.2,
      dist (g y) (fderiv ℝ ((f i).val ∘ t.val.1.symm) y,
        fderiv ℝ (fderiv ℝ ((f i).val ∘ t.val.1.symm)) y) < ε := by
    filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with i hi
    intro y hy
    dsimp only [g]
    rw [dite_eq_left hy, ← (hf i).2 t ⟨y,hy⟩]
    exact hi _
  refine ⟨fun y => (g y).1, fun y => (g y).2, ?_, ?_, ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [h ε hε] with i hi
    intro y hy
    have ht := hi y hy
    rw [Prod.dist_eq] at ht
    exact (max_lt_iff.mp ht).1
  · refine (Metric.tendstoUniformlyOn_iff (f := fun y => (g y).2)
      (F := fun i => fderiv ℝ (fderiv ℝ ((f i).val ∘ t.val.1.symm)))
      (p := atTop) (s := t.val.2)).mpr ?_
    intro ε hε
    filter_upwards [h ε hε] with i hi
    intro y hy
    have ht := hi y hy
    rw [Prod.dist_eq] at ht
    exact (max_lt_iff.mp ht).2
  · intro y
    rw [Prod.mk.eta]
    dsimp only [g]
    rw [dite_eq_left y.property]

end FourDimensions.Internal
end
end

