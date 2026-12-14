module

public import FourDimensions.Internal.Stage.LocalPrincipal
public import FourDimensions.Internal.Stage.UniformFreeze

/-! # Principal form and drift of the shifted equation in manifold charts -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff Manifold

namespace FourDimensions.Internal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Rn n) X]
  [IsManifold 𝓘(ℝ, Rn n) ∞ X]
  {F : Sym → ℝ} {H : Field2 n X → X → Sym} {h : Field2 n X}
  {e : OpenPartialHomeomorph X (Rn n)} {x : X}

attribute [local instance] arrayModule holderModule hessGroup hessSpace


private theorem smul_constant_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : Rn n → ℝ} {s : Set (Rn n)} (hp : ContDiffOn ℝ ∞ p s) (v : V) :
    ContDiffOn ℝ ∞ (fun z => p z • v) s :=
  hp.smul contDiffOn_const

private def chartDrift (p : Rn n → Sym →L[ℝ] ℝ) (d : Fin n → Rn n → Sym)
    (y : Rn n) : (Rn n →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ∑ i, p y (d i y) • ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))

private theorem shift_chart_eq (F : Sym → ℝ) (h : Field2 n X)
    {he : e ∈ atlas (Rn n) X}
    {b c : Rn n → Sym} {d : Fin n → Rn n → Sym} {a : Fin n → Fin n → Rn n → Sym}
    (hc : coefficients H e he b c d a) (f : Field2 n X) (y : Rn n) (hy : y ∈ e.target) :
    let p := fun z => fderiv ℝ F (H h (e.symm z))
    linearized F H h f (e.symm y) -
      f.val (e.symm y) * linearized F H h (fieldConst n X 1) (e.symm y) =
      frozenTrace (fun i j => p y (a i j y)) (fderiv ℝ (fderiv ℝ (f.val ∘ e.symm)) y) +
      chartDrift p d y (fderiv ℝ (f.val ∘ e.symm) y) := by
  dsimp only
  rw [linearized_one F h hc hy,linearized,hc.2.2.2.2 f _ hy,coefficients_const hc hy,
    zero_smul,add_zero, frozenTrace_apply]
  simp only [chartDrift, map_sub, map_add,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,
    Function.comp_apply,ContinuousLinearMap.apply_apply]
  simp only [mul_comm]
  abel

/-- The coefficients of the actual linearization in the chosen chart.
Removing the value at the constant-one field cancels only the zeroth
order term. The principal solver has a fixed domain of validity for all
positive shifts at least one, independently of the datum. -/
theorem shift_coordinates (α : Ioo (0 : ℝ) 1) (hc : ellipticCharts F H h)
    (hF : ContDiff ℝ ∞ F) (hh : ContMDiff 𝓘(ℝ,Rn n) 𝓘(ℝ,Sym) ∞ (H h))
    (he : e ∈ atlas (Rn n) X) (hx : x ∈ e.source) :
    ∃ (L : Rn n → HessOp n) (d : Rn n → (Rn n →L[ℝ] ℝ) →L[ℝ] ℝ),
      ContDiffOn ℝ ∞ L e.target ∧ ContDiffOn ℝ ∞ d e.target ∧
      (∀ f : Field2 n X, ∀ y ∈ e.target, linearized F H h f (e.symm y) -
        f.val (e.symm y) * linearized F H h (fieldConst n X 1) (e.symm y) =
        L y (fderiv ℝ (fderiv ℝ (f.val ∘ e.symm)) y) + d y (fderiv ℝ (f.val ∘ e.symm) y)) ∧
      ∃ U ∈ 𝓝 (e x), U ⊆ e.target ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ κ : ℝ, 1 ≤ κ →
      ∃ R : HolderSpace α (Rn n) ℝ → Rn n → ℝ,
        (∀ w z, R (w-z) = R w - R z) ∧
        ∀ w, ContDiff ℝ 2 (R w) ∧ ScaledJetBounds α κ (K * ‖w‖) (R w) ∧
          ∀ y ∈ U, L y (fderiv ℝ (fderiv ℝ (R w)) y) - κ * R w y = holderEval α ℝ y w := by
  obtain ⟨b,c,d,a,hcoef,hs⟩ := hc e he
  let p := fun y => fderiv ℝ F (H h (e.symm y))
  let A := fun y i j => p y (a i j y)
  let L := fun y => frozenTrace (A y)
  have hP : ContDiffOn ℝ ∞ p e.target :=
    (hF.fderiv_right (m := ∞) (by simp)).comp_contDiffOn
      (hh.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he))).contDiffOn
  have hd : ContDiffOn ℝ ∞ (chartDrift p d) e.target := by
    unfold chartDrift
    refine ContDiffOn.sum (fun i _ => ?_)
    let E := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))
    exact smul_constant_smooth (V := (Rn n →L[ℝ] ℝ) →L[ℝ] ℝ)
      (hP.clm_apply (hcoef.2.2.1 i)) E
  have hA : ContDiffOn ℝ ∞ A e.target :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j =>
      hP.clm_apply (hcoef.2.2.2.1 i j)
  have hL : ContDiffOn ℝ ∞ L e.target :=
    (frozenTraceCLM n).contDiff.comp_contDiffOn hA
  refine ⟨L,chartDrift p d,hL,hd,shift_chart_eq F h hcoef,?_⟩
  have hy := e.map_source hx
  obtain ⟨l,_,hl,_,hsym⟩ := hs.2 {e x} isCompact_singleton (singleton_subset_iff.mpr hy)
  have hpos (ζ : Rn n) (hζ : ζ ≠ 0) : 0 < ∑ i, ∑ j, (ζ i * ζ j) * A (e x) i j := by
    have hp := (mul_pos hl (sq_pos_of_pos (norm_pos_iff.mpr hζ))).trans_le
      (hsym (e x) (mem_singleton _) ζ).1
    simpa only [A,p,map_sum,map_smul,smul_eq_mul] using hp
  have htarget := e.open_target.mem_nhds hy
  obtain ⟨U,hU,K,hK,hsolve⟩ := local_principal_inverse α
    ((hL.contDiffAt htarget).of_le (by simp)) (A (e x)) rfl hpos
  refine ⟨U ∩ e.target,inter_mem hU htarget,inter_subset_right,K,hK,fun κ hk => ?_⟩
  obtain ⟨R,hsub,hr⟩ := hsolve κ hk
  exact ⟨R,hsub,fun w => ⟨(hr w).1,(hr w).2.1,fun y hy' => (hr w).2.2 y hy'.1⟩⟩

end FourDimensions.Internal
end
end
