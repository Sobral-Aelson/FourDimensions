module

public import FourDimensions.Internal.Stage.SegmentHolder

/-! # The finite increment equation in a chart -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff Interval

namespace FourDimensions.Internal

variable {n : ℕ} {F : Sym → ℝ} {b c : Rn n → Sym} {d : Fin n → Rn n → Sym}
  {a : Fin n → Fin n → Rn n → Sym} {f : Rn n → ℝ}
  {V : Set (Rn n)} {x y z : Rn n}

/-- Both endpoints vary, with coefficients evaluated at the second. -/
def chartPrincipal (F : Sym → ℝ) (b c : Rn n → Sym) (d : Fin n → Rn n → Sym)
    (a : Fin n → Fin n → Rn n → Sym) (f : Rn n → ℝ) (i j : Fin n)
    (p : Rn n × Rn n) : ℝ :=
  segmentDerivative F (chartMatrix b c d a f p.1, chartMatrix b c d a f p.2) (a i j p.2)

/-- The remaining terms have no divided difference of the Hessian.
This expression is defined even when both endpoints agree. -/
def chartRemainder (b c : Rn n → Sym) (d : Fin n → Rn n → Sym)
    (a : Fin n → Fin n → Rn n → Sym) (f : Rn n → ℝ) (v : Rn n)
    (p : Rn n × Rn n) : Sym :=
  let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
  segmentDerivative b p v +
    (segmentDerivative f p v • c p.2 + f p.1 • segmentDerivative c p v) +
    (∑ i, (segmentDerivative (fderiv ℝ f) p v (e i) • d i p.2 +
      fderiv ℝ f p.1 (e i) • segmentDerivative (d i) p v)) +
    ∑ i, ∑ j, fderiv ℝ (fderiv ℝ f) p.1 (e i) (e j) • segmentDerivative (a i j) p v

/-- The scalar forcing of the linear principal equation for the quotient. -/
def chartForcing (F : Sym → ℝ) (b c : Rn n → Sym) (d : Fin n → Rn n → Sym)
    (a : Fin n → Fin n → Rn n → Sym) (f : Rn n → ℝ) (v : Rn n)
    (p : Rn n × Rn n) : ℝ :=
  -segmentDerivative F (chartMatrix b c d a f p.1, chartMatrix b c d a f p.2)
    (chartRemainder b c d a f v p)

private theorem smul_step {s s' Δ t : ℝ} {u u' D : Sym}
    (h : s' - s = t • Δ) (hu : u' - u = t • D) :
    s' • u' - s • u = t • (Δ • u' + s • D) := by
  rw [smul_add,smul_comm t s,← smul_assoc,← h,← hu,sub_smul,smul_sub]
  abel

private theorem segment_step {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (g : Rn n → G) {t : ℝ} {v : Rn n} (h : z-y = t • v)
    (hg : ∀ q ∈ segment ℝ y z, ContDiffAt ℝ 1 g q) :
    g z - g y = t • segmentDerivative g (y,z) v := by
  rw [← segmentDerivative_apply_sub hg,h,map_smul]

/-- The two-jet increment with the principal Hessian difference separated. -/
theorem chartMatrix_step {t : ℝ} (ht : t ≠ 0) {v : Rn n} (h : z - y = t • v)
    (hV : IsOpen V) (hs : segment ℝ y z ⊆ V)
    (hb : ContDiffOn ℝ ∞ b V) (hc : ContDiffOn ℝ ∞ c V)
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) V) (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) V)
    (hf : ContDiffOn ℝ 2 f V) :
    let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
    chartMatrix b c d a f z - chartMatrix b c d a f y =
      t • (chartRemainder b c d a f v (y,z) + ∑ i, ∑ j,
        (t⁻¹ • (fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) y)) (e i) (e j) • a i j z) := by
  let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
  have co (g : Rn n → Sym) (hg : ContDiffOn ℝ ∞ g V) :
      g z - g y = t • segmentDerivative g (y,z) v :=
    segment_step g h (fun q hq => (hg.contDiffAt (hV.mem_nhds (hs hq))).of_le (by simp))
  have h₀ := segment_step f h (fun q hq =>
    (hf.contDiffAt (hV.mem_nhds (hs hq))).of_le (by norm_num))
  have h₁ := segment_step (fderiv ℝ f) h (fun q hq =>
    (hf.contDiffAt (hV.mem_nhds (hs hq))).fderiv_right (by norm_num))
  have h₁' (i) : fderiv ℝ f z (e i) - fderiv ℝ f y (e i) =
      t • segmentDerivative (fderiv ℝ f) (y,z) v (e i) := by
    rw [← sub_apply,h₁,smul_apply]
  have h₂ (i j) : fderiv ℝ (fderiv ℝ f) z (e i) (e j) -
      fderiv ℝ (fderiv ℝ f) y (e i) (e j) =
      t • (t⁻¹ • (fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) y)) (e i) (e j) := by
    simp only [smul_apply,sub_apply,smul_inv_smul₀ ht]
  unfold chartMatrix chartRemainder
  dsimp only
  rw [add_sub_add_comm,add_sub_add_comm,add_sub_add_comm, co b hb,
    smul_step h₀ (co c hc),← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib,smul_step (h₁' _) (co _ (hd _)),
    smul_step (h₂ _ _) (co _ (ha _ _)),Finset.sum_add_distrib,smul_add,Finset.smul_sum,e]
  abel

/-- The exact linear equation for the difference quotient of the Hessian.
The segment between the endpoints belongs to the domain and the original
nonlinear equation is only evaluated at its endpoints. -/
theorem chart_principal_step {t : ℝ} (ht : t ≠ 0) {v : Rn n} (h : z - y = t • v)
    (hV : IsOpen V) (hs : segment ℝ y z ⊆ V)
    (hF : ContDiff ℝ ∞ F) (hb : ContDiffOn ℝ ∞ b V) (hc : ContDiffOn ℝ ∞ c V)
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) V) (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) V)
    (hf : ContDiffOn ℝ 2 f V)
    (he : F (chartMatrix b c d a f z) = F (chartMatrix b c d a f y)) :
    let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
    ∑ i, ∑ j, (t⁻¹ • (fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) y)) (e i) (e j) *
      chartPrincipal F b c d a f i j (y,z) = chartForcing F b c d a f v (y,z) := by
  have heq := segmentDerivative_apply_sub (x := chartMatrix b c d a f y)
    (y := chartMatrix b c d a f z)
    (fun _ _ => (hF.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).contDiffAt)
  rw [he,sub_self,chartMatrix_step ht h hV hs hb hc hd ha hf,map_smul,
    smul_eq_mul,mul_eq_zero,or_iff_right ht,map_add] at heq
  simp only [map_sum,map_smul,smul_eq_mul] at heq
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans heq)

end FourDimensions.Internal
end
end
