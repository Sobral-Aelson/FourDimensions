module

public import FourDimensions.Internal.Stage.ChartQuotient

/-! # Uniform linear equations satisfied by directional difference quotients -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff Interval

namespace FourDimensions.Internal

variable {n : ℕ} {F : Sym → ℝ} {b c : Rn n → Sym} {d : Fin n → Rn n → Sym}
  {a : Fin n → Fin n → Rn n → Sym} {f : Rn n → ℝ}
  {x : Rn n} {V : Set (Rn n)} {α : Ioo (0 : ℝ) 1}

/-- A common bound for the principal coefficients, forcing, and the
value and gradient of the quotient uses the maximum of all four norms. -/
abbrev QuotientData (n : ℕ) :=
  ((Fin n → Fin n → ℝ) × ℝ) × ℝ × (Rn n →L[ℝ] ℝ)

private theorem data_bounds {g : Rn n × Rn n → QuotientData n}
    (hg : LocalPower α g (x,x)) {U : Set (Rn n)} (hU : U ∈ 𝓝 x) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ball x R ⊆ U ∧
      (∀ p ∈ ball (x,x) R, ‖g p‖ ≤ C) ∧
      ∀ p ∈ ball (x,x) R, ∀ q ∈ ball (x,x) R, ‖g p - g q‖ ≤ C * ‖p - q‖ ^ α.val := by
  have hm := hg.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖g (x,x)‖))
  obtain ⟨s,hs,C,hC,h⟩ := hg
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (prod_mem_nhds hU hU) (inter_mem hs hm))
  refine ⟨R,max C (‖g (x,x)‖ + 1),hR,le_max_of_le_left hC,fun y hy => ?_,
    fun p hp => ?_,fun p hp q hq => ?_⟩
  · exact (hsub (show (y,y) ∈ ball (x,x) R by
      simpa only [mem_ball, Prod.dist_eq, max_self] using hy)).1.1
  · exact le_max_of_le_right (show ‖g p‖ < ‖g (x,x)‖ + 1 from (hsub hp).2.2).le
  · exact (h _ (hsub hp).2.1 _ (hsub hq).2.1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- A Hölder linearization on pairs of nearby endpoints gives one
uniform family of equations for the actual translated quotients. -/
theorem quotient_family_of_endpoints {r l : ℝ} (hr : 0 < r) (hl : 0 < l)
    (hV : IsOpen V) (hsub : ball x r ⊆ V)
    (hf : ContDiffOn ℝ 2 f V) (hh : LocalPower α (fderiv ℝ (fderiv ℝ f)) x)
    (v : Rn n) (P : Rn n × Rn n → Fin n → Fin n → ℝ) (G : Rn n × Rn n → ℝ)
    (hdata : LocalPower α (fun p => (P p,G p)) (x,x))
    (hp : ∀ y ∈ ball x r, ∀ z ∈ ball x r, ∀ ζ : Rn n,
      l * ‖ζ‖ ^ 2 ≤ ∑ i, ∑ j, (ζ i * ζ j) * P (y,z) i j)
    (he : ∀ y ∈ ball x r, ∀ t : ℝ, t ≠ 0 → y+t • v ∈ ball x r →
      let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
      ∑ i, ∑ j, (t⁻¹ • (fderiv ℝ (fderiv ℝ f) (y+t • v) -
        fderiv ℝ (fderiv ℝ f) y)) (e i) (e j) * P (y,y+t • v) i j = G (y,y+t • v)) :
    ∃ r l C : ℝ, 0 < r ∧ 0 < l ∧ 0 ≤ C ∧ ball x (r+r) ⊆ V ∧
    ∀ t : ℝ, t ≠ 0 → ‖t • v‖ < r →
      let q := chartQuotient f v t
      let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
      let A := fun y i j => P (y,y+t • v) i j
      let g := fun y => G (y,y+t • v)
      let J := fun y => ((A y,g y),q y,fderiv ℝ q y)
      ContDiffOn ℝ 2 q (ball x r) ∧
      (∀ y ∈ ball x r, LocalPower α (fderiv ℝ (fderiv ℝ q)) y) ∧
      (∀ y ∈ ball x r, ∀ ζ : Rn n, l * ‖ζ‖ ^ 2 ≤ ∑ i, ∑ j, (ζ i * ζ j) * A y i j) ∧
      (∀ y ∈ ball x r, ∑ i, ∑ j, fderiv ℝ (fderiv ℝ q) y (e i) (e j) * A y i j = g y) ∧
      (∀ y ∈ ball x r, ‖J y‖ ≤ C) ∧
      ∀ y ∈ ball x r, ∀ z ∈ ball x r, ‖J y - J z‖ ≤ C * ‖y - z‖ ^ α.val := by
  let D := fun p : Rn n × Rn n =>
    ((P p,G p),segmentDerivative f p v,segmentDerivative (fderiv ℝ f) p v)
  have hv : LocalPower α (fun _ => v) (x,x) := localPower_of_smooth α contDiffAt_const
  have hc := hf.contDiffAt (hV.mem_nhds (hsub (mem_ball_self hr)))
  have h₁ := localPower_of_smooth α (hc.fderiv_right (m := 1) (by norm_num))
  have hD : LocalPower α D (x,x) := hdata.prodMk
    ((h₁.segmentDerivative.clm_apply hv).prodMk (hh.segmentDerivative.clm_apply hv))
  obtain ⟨R,C,hR,hC,hball,hbound,hdiff⟩ := data_bounds hD
    (inter_mem (ball_mem_nhds x hr) hh.eventually)
  have hRV : ball x R ⊆ V := fun _ hy => hsub (hball hy).1
  refine ⟨R/2,l,C,half_pos hR,hl,hC,by rw [add_halves]; exact hRV,?_⟩
  intro t ht htv
  have hyR (y) (hy : y ∈ ball x (R/2)) : y ∈ ball x R :=
    ball_subset_ball (half_lt_self hR).le hy
  have hzR (y) (hy : y ∈ ball x (R/2)) : y+t • v ∈ ball x R := by
    refine (dist_triangle (y+t • v) y x).trans_lt ?_
    rw [dist_eq_norm,add_sub_cancel_left]
    exact (add_lt_add htv (mem_ball.mp hy)).trans_eq (add_halves _)
  have hs (y) (hy : y ∈ ball x (R/2)) : segment ℝ y (y+t • v) ⊆ V :=
    ((convex_ball x R).segment_subset (hyR y hy) (hzR y hy)).trans hRV
  have hjet (y) (hy : y ∈ ball x R) := hf.contDiffAt (hV.mem_nhds (hRV hy))
  have hpair (y) (hy : y ∈ ball x (R/2)) : (y,y+t • v) ∈ ball (x,x) R := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hyR y hy,hzR y hy⟩
  have heq (y) (hy : y ∈ ball x (R/2)) :
      (((fun i j => P (y,y+t • v) i j),G (y,y+t • v)),
        chartQuotient f v t y, fderiv ℝ (chartQuotient f v t) y) = D (y,y+t • v) :=
    Prod.ext rfl (chartQuotient_lower ht hV (hs y hy) hf)
  refine ⟨fun y hy => (chartQuotient_jet (hjet y (hyR y hy))
    (hjet _ (hzR y hy))).1.contDiffWithinAt,fun y hy => ?_,fun y hy ζ => ?_,
    fun y hy => ?_,fun y hy => ?_,fun y hy z hz => ?_⟩
  · exact chartQuotient_hessian (hjet y (hyR y hy)) (hjet _ (hzR y hy))
      (hball (hyR y hy)).2 (hball (hzR y hy)).2
  · exact hp _ (hball (hyR y hy)).1 _ (hball (hzR y hy)).1 ζ
  · rw [(chartQuotient_jet (hjet y (hyR y hy)) (hjet _ (hzR y hy))).2.2]
    exact he _ (hball (hyR y hy)).1 t ht (hball (hzR y hy)).1
  · dsimp only
    rw [heq y hy]
    exact hbound _ (hpair y hy)
  · dsimp only
    rw [heq y hy,heq z hz]
    have h := hdiff _ (hpair y hy) _ (hpair z hz)
    have he : ‖((y,y+t • v) : Rn n × Rn n) - (z,z+t • v)‖ = ‖y-z‖ := by
      rw [Prod.norm_def]
      change max ‖y-z‖ ‖y+t • v - (z+t • v)‖ = _
      rw [add_sub_add_right_eq_sub,max_self]
    rwa [he] at h

/-- On one smaller ball the actual directional difference quotients
solve linear equations with a common ellipticity margin. A single Hölder
bound controls the coefficients, forcing and both lower jets uniformly
in every sufficiently small nonzero step of either sign. -/
theorem chart_quotient_estimates
    (hV : IsOpen V) (hx : x ∈ V) (hF : ContDiff ℝ ∞ F)
    (hb : ContDiffOn ℝ ∞ b V) (hc : ContDiffOn ℝ ∞ c V)
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) V) (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) V)
    (hf : ContDiffOn ℝ 2 f V) (hh : LocalPower α (fderiv ℝ (fderiv ℝ f)) x)
    (he : ∀ y ∈ V, F (chartMatrix b c d a f y) = 0)
    (hp : ∀ ζ : Rn n, ζ ≠ 0 → 0 < fderiv ℝ F (chartMatrix b c d a f x)
      (∑ i, ∑ j, (ζ i * ζ j) • a i j x)) (v : Rn n) :
    ∃ r l C : ℝ, 0 < r ∧ 0 < l ∧ 0 ≤ C ∧ ball x (r+r) ⊆ V ∧
    ∀ t : ℝ, t ≠ 0 → ‖t • v‖ < r →
      let q := chartQuotient f v t
      let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
      let A := fun y i j => chartPrincipal F b c d a f i j (y,y+t • v)
      let g := fun y => chartForcing F b c d a f v (y,y+t • v)
      let J := fun y => ((A y,g y),q y,fderiv ℝ q y)
      ContDiffOn ℝ 2 q (ball x r) ∧
      (∀ y ∈ ball x r, LocalPower α (fderiv ℝ (fderiv ℝ q)) y) ∧
      (∀ y ∈ ball x r, ∀ ζ : Rn n, l * ‖ζ‖ ^ 2 ≤ ∑ i, ∑ j, (ζ i * ζ j) * A y i j) ∧
      (∀ y ∈ ball x r, ∑ i, ∑ j, fderiv ℝ (fderiv ℝ q) y (e i) (e j) * A y i j = g y) ∧
      (∀ y ∈ ball x r, ‖J y‖ ≤ C) ∧
      ∀ y ∈ ball x r, ∀ z ∈ ball x r, ‖J y - J z‖ ≤ C * ‖y - z‖ ^ α.val := by
  obtain ⟨r,l,hr,hl,hsub,hA⟩ := chart_symbol_averaged hV hx hF hb hc hd ha hf hp
  have hU := hV.mem_nhds hx
  refine quotient_family_of_endpoints hr hl hV hsub hf hh v
    (fun p i j => chartPrincipal F b c d a f i j p)
    (chartForcing F b c d a f v) ?_ ?_ ?_
  · exact chart_increment_localPower hF (hb.contDiffAt hU) (hc.contDiffAt hU)
      (fun i => (hd i).contDiffAt hU) (fun i j => (ha i j).contDiffAt hU)
      (hf.contDiffAt hU) hh v
  · intro y hy z hz ζ
    have h := hA z hz y hy z hz ζ
    simp only [map_sum,map_smul,smul_eq_mul] at h
    exact h
  · intro y hy t ht hz
    exact chart_principal_step ht (add_sub_cancel_left y (t • v)) hV
      (((convex_ball x r).segment_subset hy hz).trans hsub)
      hF hb hc hd ha hf ((he _ (hsub hz)).trans (he _ (hsub hy)).symm)

end FourDimensions.Internal
end
end
