module

public import FourDimensions.Internal.Limits.Data
public import FourDimensions.Internal.Limits.Cubic

/-! # Joint regularity of the parameter families in Lemma 4.1

The only possibly singular log is multiplied by the cubic correction.
We use its joint C² regularity including the limit parameter, and the
ordinary smooth logarithm where the limiting argument is positive.
-/

public section
noncomputable section
set_option autoImplicit false
namespace FourDimensions.Internal

private lemma cubic_log_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {x : E} {b s t : E → ℝ}
    (hb : ContDiffAt ℝ k b x) (hs : ContDiffAt ℝ k s x) (ht : ContDiffAt ℝ k t x)
    (h : k = 2 ∨ 0 < b x ^ 2 + (s x ^ 2 + t x ^ 2)) :
    ContDiffAt ℝ k (fun y => cubicLog (b y) (s y) (t y)) x := by
  rcases h with rfl | hpos
  · let F := fun y => (!₂[b y, s y, t y] : Rn 3)
    have hF : ContDiffAt ℝ 2 F x := by
      apply contDiffAt_euclidean.mpr
      intro i
      fin_cases i
      · exact hb
      · exact hs
      · exact ht
    have hN (y : E) : ‖F y‖ ^ 2 = b y ^ 2 + (s y ^ 2 + t y ^ 2) := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, add_assoc]
      rfl
    have hc := cubic_log_smooth.contDiffAt.comp x hF
    simp only [Function.comp_def, hN] at hc
    exact hc
  · have hq := (hs.pow 2).add (ht.pow 2)
    exact ((hs.sub ht).mul hq).mul (((hb.pow 2).add hq).log hpos.ne')

private lemma components_smooth (k : ℕ) :
    ContDiff ℝ k (fun x => ‖xi x‖ ^ 2) ∧ ContDiff ℝ k (fun x => ‖eta x‖ ^ 2) ∧
    ContDiff ℝ k Y2 ∧ ContDiff ℝ k B := by
  have pr (i : Fin 4) : ContDiff ℝ k (fun y : Rn 4 => y i) :=
    contDiff_euclidean.mp (contDiff_id (E := Rn 4)) i
  unfold Y2 B
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, xi, eta]
  exact ⟨((pr 0).mul (pr 0)).add ((pr 1).mul (pr 1)),
    ((pr 2).mul (pr 2)).add ((pr 3).mul (pr 3)),
    contDiff_const.mul (((pr 0).mul (pr 2)).sub ((pr 1).neg.mul (pr 3))),
    contDiff_const.mul (((pr 0).mul (pr 3)).add ((pr 1).neg.mul (pr 2)))⟩

private lemma orig_coordinates_smooth (x : Rn 4) (hx : x ≠ 0) (k : ℕ) :
    ContDiffAt ℝ k pOrig x ∧ ContDiffAt ℝ k tOrig x := by
  obtain ⟨hξ, hη, hy, hB⟩ := components_smooth k
  have hN : ContDiffAt ℝ k (fun y : Rn 4 => ‖y‖ ^ 2) x := contDiffAt_id.norm_sq ℝ
  have hn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  exact ⟨(((hξ.sub hη).contDiffAt.div hN hn).pow 2).sub
    ((hy.contDiffAt.div hN hn).pow 2), contDiffAt_const.mul (hB.contDiffAt.div hN hn)⟩

/-- Continuity of the two angular arguments on the punctured space. -/
theorem orig_continuous (x : Rn 4) (hx : x ≠ 0) :
    ContinuousAt pOrig x ∧ ContinuousAt tOrig x := by
  obtain ⟨hp, ht⟩ := orig_coordinates_smooth x hx 0
  exact ⟨hp.continuousAt, ht.continuousAt⟩

/-- The original family is jointly C² off the origin, with higher regularity
where the regularized logarithm has positive argument. -/
theorem original_smooth (p : ℝ × ℝ) (x : Rn 4) (hx : x ≠ 0) (k : ℕ)
    (h : k = 2 ∨ 0 < p.1 ^ 2 + (pOrig x ^ 2 + tOrig x ^ 2)) :
    ContDiffAt ℝ k (Function.uncurry originalFamily) (p, x) := by
  have hp : ContDiffAt ℝ k Prod.fst (p, x) := contDiffAt_fst
  have hy : ContDiffAt ℝ k Prod.snd (p, x) := contDiffAt_snd
  obtain ⟨hs, ht⟩ := orig_coordinates_smooth x hx k
  have hs' := hs.comp (p, x) hy
  have ht' := ht.comp (p, x) hy
  have hc := cubic_log_comp (k := k) hp.fst hs' ht' h
  have hB := (components_smooth k).2.2.2.contDiffAt.comp (p, x) hy
  have hL := (hy.norm ℝ hx).log (norm_ne_zero_iff.mpr hx)
  exact ((hy.norm_sq ℝ).mul ((hs'.div_const 4).add ((hp.snd.mul hc).div_const 32))).add
    (((hp.fst.pow 2).mul hB).mul hL)

/-- The rescaled family has joint C² regularity including zero scale on the
chart. It has every finite order where the log argument is positive. -/
theorem chart_smooth (p : ℝ × ℝ × ℝ × ℝ) (x : Rn 4) (hx : xi x ≠ 0) (k : ℕ)
    (h : k = 2 ∨ 0 < p.2.1 ^ 2 + (scaleP p.1 x ^ 2 + scaleT p.1 x ^ 2)) :
    ContDiffAt ℝ k (Function.uncurry chartFamily) (p, x) := by
  have hp : ContDiffAt ℝ k Prod.fst (p, x) := contDiffAt_fst
  have hy : ContDiffAt ℝ k Prod.snd (p, x) := contDiffAt_snd
  obtain ⟨hξ, hη, h₂, hB⟩ := components_smooth k
  have hu := hξ.contDiffAt.comp (p, x) hy
  have hv := hη.contDiffAt.comp (p, x) hy
  have hY := h₂.contDiffAt.comp (p, x) hy
  have hB' := hB.contDiffAt.comp (p, x) hy
  have hr := (hp.fst.pow 2).mul hv
  have hN := hu.add hr
  have hpos : 0 < scaleNorm p.1 x :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hs : ContDiffAt ℝ k (fun q => scaleP q.1.1 q.2) (p, x) :=
    ((contDiffAt_const.mul (hu.sub hr)).mul hY).div (hN.pow 2) (pow_ne_zero _ hpos.ne')
  have ht : ContDiffAt ℝ k (fun q => scaleT q.1.1 q.2) (p, x) :=
    (contDiffAt_const.mul hB').div hN hpos.ne'
  have hC := (hs.sub ht).mul ((hs.pow 2).add (ht.pow 2))
  have hL := cubic_log_comp (k := k) hp.snd.fst hs ht h
  exact (((hY.neg.mul hv).div hN hpos.ne').add
    ((hN.div_const 32).mul ((hp.snd.snd.fst.mul hC).add (hp.snd.snd.snd.mul hL)))).add
    (((hp.snd.fst.pow 2).mul hB').mul ((hN.log hpos.ne').div_const 2))

end FourDimensions.Internal
end
end
