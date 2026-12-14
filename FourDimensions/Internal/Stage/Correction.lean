module

public import FourDimensions.Internal.Stage.Restriction
public import FourDimensions.Internal.Stage.KernelMap

/-! # Polynomial correction in operator norm -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace FourDimensions.Internal

open MeasureTheory Metric

variable {E Q : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

variable {X U : Type*} [MetricSpace X] [NormedAddCommGroup U] [NormedSpace ℝ U]
  {α : Ioo (0 : ℝ) 1}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type*} [Fintype ι]

/-- The correction maps are bounded in the parameter norm at each
degree and converge after restriction in the operator norm. -/
theorem polynomial_correction [CompleteSpace Q] (s : SphereModel E Q)
    (b : OrthonormalBasis ι ℝ E) (o : ↥(sphere (0 : E) 1))
    (j : X → E) (hj : ∀ x, ‖j x‖ = 1) {L : ℝ}
    (hlip : ∀ x y, ‖j x - j y‖ ≤ L * dist x y)
    (i : U →L[ℝ] HolderSpace α X ℝ) (R : Q →L[ℝ] HolderSpace α X ℝ)
    (hr : ∀ q x, holderEval α ℝ x (R q) = s.ev (j x) q)
    (hd : ExtensionBound i j o) (μ : ℝ) :
    ∃ T : ℕ → U →L[ℝ] Q, Tendsto (fun n => R.comp (T n)) atTop (𝓝 (μ • i)) ∧
      ∀ n u, T n u ∈ markedSpace s b o := by
  obtain ⟨D,C,hC,hD⟩ := hd
  choose B hB using fun n => exists_marked_average_map s.ev s.ext s.smooth n o
  let V := fun n => (B n).comp D
  have hV (n) (u : U) : V n u ∈ markedSpace s b o := by
    obtain ⟨p,_,hz,hp⟩ := markedAverage_polynomial b n o (D u).continuous
    exact ⟨(hB n (D u) o).trans ((hp o).trans hz),p,fun x hx =>
      let z : ↥(sphere (0 : E) 1) := ⟨x,by simp [hx]⟩
      (hB n (D u) z).trans (hp z)⟩
  let ν := (volume : Measure E).toSphere
  let c := fun n => max 2 (4 * L) * (8 * C * kernelDelta ν n)
  have hbound (n : ℕ) : ‖R.comp (V n) - i‖ ≤ c n := by
    have hδ := kernelDelta_nonneg ν n
    apply ContinuousLinearMap.opNorm_le_bound _ (by unfold c; positivity)
    intro u
    obtain ⟨f,hf,ho,hf',he,hi⟩ := hD u
    obtain ⟨p,_,_,hp,hg⟩ := kernel_polynomial_estimate b (j := 1) (f := f)
      (by simpa using hf) o ho (by positivity) hf' n
    let g := fun x => MvPolynomial.eval (fun k => ⟪b k,x⟫) p
    have hge (x : X) : holderEval α ℝ x ((R.comp (V n) - i) u) = (g - f) (j x) := by
      let z : ↥(sphere (0 : E) 1) := ⟨j x,by simp [hj]⟩
      rw [sub_apply,ContinuousLinearMap.comp_apply,map_sub,hr,Pi.sub_apply,hi]
      exact congrArg (· - holderEval α ℝ x (i u))
        ((hB n (D u) z).trans ((congrArg (fun a => markedAverage ν n o a z)
          (funext he)).trans (hp z).symm))
    have hsm : Differentiable ℝ (g-f) :=
      ((basis_polynomial_contDiff b p 2).sub hf).differentiable (by norm_num)
    apply (pullback_bound _ j hj hlip hsm (by change 0 ≤ 8 * (C * ‖u‖) * kernelDelta ν n; positivity)
      hg hge).trans
    unfold c
    change max 2 (4*L) * (8 * (C * ‖u‖) * kernelDelta ν n) ≤ _
    exact le_of_eq (by ring)
  have hc : Tendsto c atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((kernelDelta_tendsto ν).const_mul (8 * C)).const_mul (max 2 (4 * L))
  have ht : Tendsto (fun n => R.comp (V n)) atTop (𝓝 i) := by
    have hn : Tendsto (fun n => ‖R.comp (V n) - i‖) atTop (𝓝 0) :=
      squeeze_zero (fun n => norm_nonneg (R.comp (V n) - i)) hbound hc
    exact (@tendsto_iff_norm_sub_tendsto_zero ℕ (U →L[ℝ] HolderSpace α X ℝ) _ (fun n => R.comp (V n)) atTop i).mpr hn
  refine ⟨fun n => μ • V n,?_,fun n u => (markedSpace s b o).smul_mem μ (hV n u)⟩
  have eq (n) : R.comp (μ • V n) = μ • R.comp (V n) := by
    ext u
    simp only [ContinuousLinearMap.comp_apply,smul_apply,map_smul]
  simp only [eq]
  exact ht.const_smul μ

end FourDimensions.Internal
end
end

