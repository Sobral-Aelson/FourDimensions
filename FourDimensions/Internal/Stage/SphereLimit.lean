module

public import FourDimensions.Internal.Stage.SphereModel
public import FourDimensions.Internal.Rational.KernelApprox

/-! # Marked polynomial convergence and recovery

The rotation norm transfers the kernel estimate to the parameter space.
In the other direction the same norm bounds all mixed derivatives through
order three of any marked representative of a corrected parameter.
-/

public section
noncomputable section
set_option autoImplicit false
open Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace FourDimensions.Internal

variable {E Q ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [Fintype ι]

/-- Recover one marked polynomial with the derivative bound dictated by
the distance to the original parameter. -/
theorem marked_recovery (s : SphereModel E Q) (b : OrthonormalBasis ι ℝ E)
    (o : ↥(sphere (0 : E) 1)) (q₀ : Q) (f : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (he : ∀ x, ‖x‖ = 1 → s.ev x q₀ = f x) {q : Q} (hq : q ∈ markedSpace s b o) :
    ∃ p : MvPolynomial ι ℝ, let g := fun x => MvPolynomial.eval (fun i => ⟪b i,x⟫) p
      g o.val = 0 ∧ (∀ x, ‖x‖ = 1 → s.ev x q = g x) ∧ RotationBound 3 (g - f) ‖q-q₀‖ := by
  obtain ⟨hz, p, hp⟩ := hq
  refine ⟨p, (hp o.val (norm_eq_of_mem_sphere o)).symm.trans hz, hp, ?_⟩
  have hd := (basis_polynomial_contDiff b p ∞).sub hf
  exact (s.norm (q-q₀) _ hd (fun x hx => by rw [map_sub, hp x hx, he x hx])
    _ (norm_nonneg _)).mp le_rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Use the degree-j marked averages of a smooth representative as
the sequence of parameters for the implicit function theorem. -/
theorem marked_sequence (s : SphereModel E Q) (b : OrthonormalBasis ι ℝ E)
    (o : ↥(sphere (0 : E) 1)) (q₀ : Q) (f : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (ho : f o.val = 0) (he : ∀ x, ‖x‖ = 1 → s.ev x q₀ = f x) :
    ∃ q : ℕ → Q, Tendsto q atTop (𝓝 q₀) ∧ ∀ j, q j ∈ markedSpace s b o := by
  have hf₄ : ContDiff ℝ (↑(3 + 1 : ℕ) : ℕ∞ω) f := hf.of_le (by simp)
  obtain ⟨C, hC, hb⟩ := rotationBound_exists (3 + 1) hf₄
  let μ := (volume : Measure E).toSphere
  have h (j : ℕ) : ∃ q ∈ markedSpace s b o, ‖q-q₀‖ ≤ 8 * C * kernelDelta μ j := by
    obtain ⟨p, _, hp, _, hd⟩ := kernel_polynomial_estimate b (j := 3) hf₄ o ho hC.le hb j
    have hg := basis_polynomial_contDiff b p ∞
    obtain ⟨q, hq⟩ := s.smooth _ hg
    refine ⟨q, ⟨(hq o.val (norm_eq_of_mem_sphere o)).trans hp, p, hq⟩, ?_⟩
    have hδ := kernelDelta_nonneg μ j
    exact (s.norm (q-q₀) _ (hg.sub hf) (fun x hx => by rw [map_sub, hq x hx, he x hx])
      _ (by positivity)).mpr hd
  choose q hq hδ using h
  refine ⟨q, tendsto_iff_norm_sub_tendsto_zero.mpr ?_, hq⟩
  apply squeeze_zero (fun _ => norm_nonneg _) hδ
  simpa only [mul_zero] using (kernelDelta_tendsto μ).const_mul (8 * C)

end FourDimensions.Internal
end
end
