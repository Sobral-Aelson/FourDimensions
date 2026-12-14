module

public import FourDimensions.Statements.LocalCk

/-! # Compact convergence of spatial derivatives in a jointly smooth family -/

public section
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma partial_smooth {n : WithTop ℕ∞} {F : E → Rn 4 → ℝ} {z : E × Rn 4}
    (hf : ContDiffAt ℝ n (Function.uncurry F) z) (j : ℕ) {m : WithTop ℕ∞}
    (h : m + j ≤ n) :
    ContDiffAt ℝ m (fun a : E × Rn 4 => iteratedFDeriv ℝ j (F a.1) a.2) z := by
  induction j generalizing m with
  | zero =>
    rw [Nat.cast_zero, add_zero] at h
    exact (continuousMultilinearCurryFin0 ℝ (Rn 4) ℝ).symm.contDiff.comp_contDiffAt z
      (hf.of_le h)
  | succ j ih =>
    rw [Nat.cast_succ, add_comm _ 1, ← add_assoc] at h
    have hd := ih h
    have he : ContDiffAt ℝ (m + 1) (Function.uncurry
        (fun a : E × Rn 4 => iteratedFDeriv ℝ j (F a.1))) (z, z.2) :=
      hd.comp (g := fun a : E × Rn 4 => iteratedFDeriv ℝ j (F a.1) a.2) (z, z.2) (show ContDiffAt ℝ (m + 1)
        (fun p : (E × Rn 4) × Rn 4 => (p.1.1, p.2)) (z, z.2) by fun_prop)
    have hk := he.fderiv (g := Prod.snd) contDiffAt_snd le_rfl
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Rn 4) ℝ).symm.contDiff
      |>.comp_contDiffAt z hk

private lemma partial_continuous {n : ℕ} {F : E → Rn 4 → ℝ} {z : E × Rn 4}
    (hf : ContDiffAt ℝ n (Function.uncurry F) z) (j : ℕ) (hj : j ≤ n) :
    ContinuousAt (fun a : E × Rn 4 => iteratedFDeriv ℝ j (F a.1) a.2) z :=
  (partial_smooth hf j (m := 0) (by rw [zero_add]; exact_mod_cast hj)).continuousAt

omit [NormedSpace ℝ E] in
private lemma uniform_on_compact {Y : Type*} [NormedAddCommGroup Y]
    {p : ℕ → E} {q : E} (hp : Tendsto p atTop (𝓝 q)) {K : Set (Rn 4)} (hK : IsCompact K)
    (G : E × Rn 4 → Y) (hcG : ∀ x ∈ K, ContinuousAt G (q, x)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ x ∈ K, ‖G (p n, x) - G (q, x)‖ < δ := by
  have he : {a : E × Rn 4 | ‖G a - G (q, a.2)‖ < δ} ∈ 𝓝 q ×ˢ 𝓝ˢ K := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro x hx
    rw [← nhds_prod_eq]
    have hc : ContinuousAt G (q, x) := hcG x hx
    have hd : ContinuousAt (fun a : E × Rn 4 => G (q, a.2)) (q, x) :=
      hc.comp (f := fun a : E × Rn 4 => (q, a.2)) (show ContinuousAt (fun a : E × Rn 4 => (q, a.2)) (q, x) by fun_prop)
    exact (hc.sub hd).norm.eventually (gt_mem_nhds (by simp [hδ]))
  obtain ⟨u, hu', v, hv, he'⟩ := Filter.mem_prod_iff.mp he
  filter_upwards [hp.eventually hu'] with n hn
  intro x hx
  exact he' (show (p n, x) ∈ u ×ˢ v from ⟨hn, subset_of_mem_nhdsSet hv hx⟩)

/-- Local Cᵏ convergence on an open set follows from joint smoothness at all parameter
values in the sequence and at its limit. No smoothness outside those fibers is needed. -/
theorem local_ck_family {k : ℕ} {U : Set (Rn 4)} (hu : IsOpen U) {p : ℕ → E} {q : E}
    (hp : Tendsto p atTop (𝓝 q)) (F : E → Rn 4 → ℝ)
    (hseq : ∀ n, ∀ x ∈ U, ContDiffAt ℝ k (Function.uncurry F) (p n, x))
    (hlim : ∀ x ∈ U, ContDiffAt ℝ k (Function.uncurry F) (q, x)) :
    local_ck k U (fun n => F (p n)) (F q) := by
  refine ⟨hu, ?_, ?_, ?_⟩
  · intro x hx
    exact ((hlim x hx).comp x (show ContDiffAt ℝ k (fun y => (q, y)) x by
      fun_prop)).contDiffWithinAt
  · intro n x hx
    exact ((hseq n x hx).comp x (show ContDiffAt ℝ k (fun y => (p n, y)) x by
      fun_prop)).contDiffWithinAt
  intro K hK hKU j hj δ hδ
  let G := fun a : E × Rn 4 => iteratedFDeriv ℝ j (F a.1) a.2
  exact uniform_on_compact hp hK G (fun x hx => partial_continuous (hlim x (hKU hx)) j hj) hδ

/-- Only the restrictions to the open domain enter local Cᵏ convergence. -/
theorem local_ck_congr {k : ℕ} {U : Set (Rn 4)} {f g : ℕ → Rn 4 → ℝ} {u v : Rn 4 → ℝ}
    (h : local_ck k U f u) (e : ∀ n, EqOn (f n) (g n) U) (e' : EqOn u v U) :
    local_ck k U g v := by
  obtain ⟨hu, hf, hn, ht⟩ := h
  refine ⟨hu, hf.congr e'.symm, fun n => (hn n).congr (e n).symm, ?_⟩
  intro K hK hKU j hj δ hδ
  filter_upwards [ht K hK hKU j hj δ hδ] with n hfn
  intro x hx
  have hU := hu.mem_nhds (hKU hx)
  have hg : f n =ᶠ[𝓝 x] g n := Filter.eventuallyEq_of_mem hU (e n)
  have hv : u =ᶠ[𝓝 x] v := Filter.eventuallyEq_of_mem hU e'
  rw [← (hg.iteratedFDeriv ℝ j).eq_of_nhds, ← (hv.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hfn x hx

end FourDimensions.Internal
end
end
