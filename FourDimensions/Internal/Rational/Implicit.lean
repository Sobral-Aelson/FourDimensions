module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-! # The Banach-space correction in Proposition 6.1

Work in coordinates centered at the original angular profile. The change
of variables (q,k) ↦ (q − T k,k) replaces the partial derivative L by
L − R T. Invertibility is open in operator norm, so the implicit function
theorem can be used with a single fixed correction operator throughout
the approximating sequence.
-/

public section
noncomputable section
set_option autoImplicit false
open Filter Topology

namespace FourDimensions.Internal

variable {Q X Y : Type*}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Local solution of the corrected equation, for a fixed bounded operator T
whose contribution makes the derivative in the second variable invertible. -/
theorem implicit_correction (q₀ : Q) (R : Q →L[ℝ] Y) (L : X →L[ℝ] Y) (P : Q × X → Y)
    (h0 : P (q₀, 0) = 0) (hP : ContDiffAt ℝ 1 P (q₀, 0))
    (hD : fderiv ℝ P (q₀, 0) = R.coprod L)
    (T : X →L[ℝ] Q) (hInv : (L - R.comp T).IsInvertible) :
    ∃ ψ : Q → X, ψ q₀ = 0 ∧ ContinuousAt ψ q₀ ∧
      ∀ᶠ q in 𝓝 q₀, P (q - T (ψ q), ψ q) = 0 := by
  let π₁ := ContinuousLinearMap.fst ℝ Q X
  let π₂ := ContinuousLinearMap.snd ℝ Q X
  let S := (π₁ - T.comp π₂).prod π₂
  have hS (q : Q) (k : X) : S (q, k) = (q - T k, k) := rfl
  have hs : S (q₀, 0) = (q₀, 0) := by rw [hS, map_zero, sub_zero]
  have hd : HasStrictFDerivAt P (R.coprod L) (S (q₀, 0)) := by
    rw [hs, ← hD]
    exact hP.hasStrictFDerivAt one_ne_zero
  have hcomp := hd.comp (q₀, 0) S.hasStrictFDerivAt
  have hpartial : (((R.coprod L).comp S).comp
      (ContinuousLinearMap.inr ℝ Q X)).IsInvertible := by
    have e : ((R.coprod L).comp S).comp (ContinuousLinearMap.inr ℝ Q X) = L - R.comp T := by
      ext k
      change R (0 - T k) + L k = L k - R (T k)
      rw [zero_sub, map_neg, add_comm, sub_eq_add_neg]
    rwa [e]
  let ψ := hcomp.implicitFunctionOfProdDomain hpartial
  have hψ : ψ q₀ = 0 :=
    (hcomp.eventually_apply_eq_iff_implicitFunctionOfProdDomain hpartial).self_of_nhds.mp rfl
  refine ⟨ψ, hψ, (hcomp.hasStrictFDerivAt_implicitFunctionOfProdDomain hpartial).continuousAt, ?_⟩
  filter_upwards [hcomp.eventually_apply_implicitFunctionOfProdDomain hpartial] with q hq
  exact hq.trans ((congrArg P hs).trans h0)

/-- With approximations converging in the indicated two norms, fix one
index N and solve the corrected equation along the entire tail. Membership
in the prescribed submodule is preserved without requiring it to be closed. -/
theorem banach_correction (q₀ : Q) (μ : ℝ) (i : X →L[ℝ] Y) (R : Q →L[ℝ] Y)
    (L : X →L[ℝ] Y) (P : Q × X → Y)
    (h0 : P (q₀, 0) = 0) (hP : ContDiffAt ℝ 1 P (q₀, 0))
    (hD : fderiv ℝ P (q₀, 0) = R.coprod L)
    (hμ : (L - μ • i).IsInvertible)
    (T : ℕ → X →L[ℝ] Q) (hT : Tendsto (fun n => R.comp (T n)) atTop (𝓝 (μ • i)))
    (q : ℕ → Q) (hq : Tendsto q atTop (𝓝 q₀))
    (B : Submodule ℝ Q) (hB : ∀ j, q j ∈ B) (hTB : ∀ n k, T n k ∈ B) :
    ∃ N : ℕ, (L - R.comp (T N)).IsInvertible ∧ ∃ k : ℕ → X,
      Tendsto k atTop (𝓝 0) ∧ Tendsto (fun j => q j - T N (k j)) atTop (𝓝 q₀) ∧
      (∀ j, q j - T N (k j) ∈ B) ∧ ∀ᶠ j in atTop, P (q j - T N (k j), k j) = 0 := by
  obtain ⟨N, hN⟩ := ((hT.const_sub L).eventually hμ.eventually_nhds).exists
  obtain ⟨ψ, hψ, hc, he⟩ := implicit_correction q₀ R L P h0 hP hD (T N) hN
  have hk : Tendsto (ψ ∘ q) atTop (𝓝 0) := hψ ▸ hc.tendsto.comp hq
  refine ⟨N, hN, ψ ∘ q, hk, ?_, fun j => B.sub_mem (hB j) (hTB N _), hq.eventually he⟩
  have ht := ((T N).continuous.tendsto 0).comp hk
  rw [map_zero] at ht
  exact (sub_zero q₀) ▸ hq.sub ht

end FourDimensions.Internal
end
end
