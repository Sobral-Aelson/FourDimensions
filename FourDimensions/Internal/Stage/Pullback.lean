module

public import FourDimensions.Internal.Stage.Sections
public import FourDimensions.Internal.Stage.Chart
public import FourDimensions.Internal.Stage.SymbolSection
public import FourDimensions.Internal.Rational.Maximum

/-! # Chart coefficients and strict ellipticity on the same charts -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace Manifold

namespace FourDimensions.Internal

variable {n : ℕ} {X : Type} [MetricSpace X] [ChartedSpace (Rn n) X]
    [IsManifold 𝓘(ℝ, Rn n) ∞ X] {p : Punctured → X} {S : Set (Rn 4)}

/-- Apply the two-jet chain rule on local sections and use exactly its
principal matrices to test the linearization, in both geometries. -/
theorem pullback_charts (charts : quotientCharts (n := n) p S)
    (branch : angularFibers p ∨ ∃ ε : ℝ, 0 < ε ∧ periodicFibers ε p)
    (d : Rn 4 → ℝ) (hd : ∀ x ≠ 0, ContDiffAt ℝ ∞ d x)
    (g : Field2 n X → Rn 4 → ℝ) (hg : ∀ h, ∀ x : Punctured,
      g h x.val = d x.val + ‖x.val‖ ^ 2 * h.val (p x))
    (H : Field2 n X → X → Sym)
    (hH : ∀ h, ∀ x : Punctured, x.val ∈ S → H h (p x) = hessMatrix (g h) x.val)
    (h₀ : Field2 n X) {F : Sym → ℝ} (hf : ContDiff ℝ ∞ F) (he : elliptic F) :
    ellipticCharts F H h₀ := by
  intro e he'
  obtain ⟨σ,φ,hs,hr,hcoord⟩ := charts e he'
  have hx (y) (hy : y ∈ e.target) : σ y ≠ 0 := (hr y hy).2.choose
  have hsection (y) (hy : y ∈ e.target) : p ⟨σ y,hx y hy⟩ = e.symm y := (hr y hy).2.choose_spec
  have hc (y) (hy : y ∈ e.target) := hcoord ⟨σ y,hx y hy⟩
    (show p ⟨σ y,hx y hy⟩ ∈ e.source by rw [hsection y hy]; exact e.map_target hy)
  have hp (y) (hy : y ∈ e.target) : φ (σ y) = y := by
    obtain ⟨_,_,ha⟩ := (hc y hy).2.self_of_nhds
    exact ha.trans ((congrArg e (hsection y hy)).trans (e.right_inv hy))
  have hφ (y) (hy : y ∈ e.target) : ContDiffAt ℝ ∞ φ (σ y) := (hc y hy).1
  have hh (h : Field2 n X) (y) (hy : y ∈ e.target) :
      H h (e.symm y) = hessMatrix (fun z => d z + ‖z‖^2 * h.val (e.symm (φ z))) (σ y) := by
    rw [← hsection y hy,hH h _ (hr y hy).1]
    apply hess_congr
    filter_upwards [(hc y hy).2] with z hz
    obtain ⟨h0,hp',hz'⟩ := hz
    rw [hz',e.left_inv hp']
    exact hg h ⟨z,h0⟩
  obtain ⟨b,c,d',a,hcoef,ha⟩ := chart_matrices H e he' σ φ d hs hp hφ
    (fun y hy => hd _ (hx y hy)) hh
  refine ⟨b,c,d',a,hcoef,chart_symbol_bounds hf he _ _ _ hcoef.2.2.2.1 ?_⟩
  intro y hy ζ hz
  have hs' := section_surjective (hs.contDiffAt (e.open_target.mem_nhds hy)) (hφ y hy)
    ((e.open_target.eventually_mem hy).mono hp)
  let A := fun i j => a i j y
  rcases branch with h | ⟨ε,hε,_⟩
  · apply angular_section_rank (a := A) (hx y hy) (ha y hy) hs' hz
    exact angular_kernel h e (hx y hy) (hφ y hy)
      ((hc y hy).2.mono fun _ ⟨h₁,_,h₃⟩ => ⟨h₁,h₃⟩)
  · exact phase_section_rank (a := A) hε (hx y hy) (ha y hy) hs' hz

end FourDimensions.Internal
end
end

