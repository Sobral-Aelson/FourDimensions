module

public import FourDimensions.Internal.Geometry.Hessian
public import FourDimensions.Internal.Geometry.Hopf
public import FourDimensions.Internal.Geometry.Rigidity
public import FourDimensions.Internal.Geometry.Signs
public import FourDimensions.Internal.Geometry.Tangents

/-! # Changes of the homogeneous Hessian on the cone -/

public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace FourDimensions.Internal

/-- The diagonal of the homogeneous Hessian as a function of the lift and the test vector. -/
@[expose] def baseH (x v : Rn 4) : ℝ := fderiv ℝ (fderiv ℝ homogeneous) x v v

/-- The decomposition on all phase planes at unit lifts. -/
theorem baseH_split (x : Rn 4) (hx : ‖x‖ = 1) (w : ℂ) (s t : ℝ) :
    baseH x (planeVec w s t) =
    ‖w‖ ^ 2 * fixedPart (planar x) s t + oscPart x w s t := by
  rw [baseH, homogeneous_hessian x _ hx]
  exact split_plane x w s t hx

private lemma baseH_diff (x v : Rn 4) (hx : ‖x‖ = 1) :
    DifferentiableAt ℝ (fun y => baseH y v) x := by
  have he : ContDiffAt ℝ 3 homogeneous x := homogeneous_smooth x hx
  have hd := (he.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  exact ((hd.clm_apply contDiffAt_const).clm_apply contDiffAt_const).differentiableAt_one

private lemma osc_part_deriv (x X : Rn 4) (w : ℂ) (s t : ℝ) :
    let f := fun y => oscPart y w s t
    DifferentiableAt ℝ f x ∧ fderiv ℝ f x X =
      (w ^ 2 * fderiv ℝ (fun y => swing y s t) x X).re := by
  have hd := (swing_diff x s t).hasFDerivAt.const_mul (w ^ 2)
  have h := Complex.reCLM.hasFDerivAt.comp x hd
  exact ⟨h.differentiableAt, DFunLike.congr_fun h.fderiv X⟩

/-- The derivative of the sphere identity along an arbitrary real tangent. -/
theorem baseH_tangent (x X : Rn 4) (hx : ‖x‖ = 1) (ho : ⟪x, X⟫ = 0)
    (w : ℂ) (s t : ℝ) :
    let h := planar x
    let d := fderiv ℝ planar x X
    fderiv ℝ (fun y => baseH y (planeVec w s t)) x X =
      ‖w‖ ^ 2 * (-fderiv ℝ P h d * (s ^ 2 + t ^ 2) +
        (fderiv ℝ diskMap h d) 0 * (s ^ 2 - t ^ 2) +
        (fderiv ℝ diskMap h d) 1 * (2 * s * t)) +
      (w ^ 2 * fderiv ℝ (fun y => swing y s t) x X).re := by
  obtain ⟨hf, ef⟩ := fixed_part_deriv x X s t
  obtain ⟨hg, eg⟩ := osc_part_deriv x X w s t
  have hh := (hf.hasFDerivAt.const_mul (‖w‖ ^ 2)).add hg.hasFDerivAt
  refine (tangent_deriv_eq hx ho (baseH_diff _ _ hx) hh.differentiableAt
    (fun y hy => baseH_split y hy w s t)).trans ?_
  rw [hh.fderiv]
  dsimp only
  rw [← ef, ← eg]
  rfl

private lemma swing_separates (x y : Sphere) (he : planar x.val = planar y.val)
    (hp : x.val ≠ y.val) (hm : x.val ≠ -y.val) (hne : ¬ same_exception x y) :
    ¬ ∀ s t, swing x.val s t - swing y.val s t = 0 := by
  intro hs
  have h (s t) := sub_eq_zero.mp (hs s t)
  by_cases hx : oscFactor x.val = 0
  · by_cases hy : oscFactor y.val = 0
    · rw [planar_eq_hopf, planar_eq_hopf] at he
      exact hne ⟨(osc_eq_zero_iff x).mp hx, (osc_eq_zero_iff y).mp hy, he⟩
    rcases swing_eq_imp y.val x.val y.property x.property hy (fun s t => (h s t).symm) with e | e
    · exact hp e.symm
    · exact hm (neg_eq_iff_eq_neg.mp e.symm)
  exact (swing_eq_imp _ _ x.property y.property hx h).elim hp hm

/-- Pair clause of Proposition 3.3 with the specified homogeneous representative. -/
theorem baseH_pair_signs (x y : Sphere) (hp : x.val ≠ y.val) (hm : x.val ≠ -y.val)
    (hne : ¬ same_exception x y) : both_signs (fun v => baseH x.val v - baseH y.val v) := by
  refine signs_of_phase _ (P (planar x.val) - P (planar y.val))
    (diskMap (planar x.val) - diskMap (planar y.val))
    (fun s t => swing x.val s t - swing y.val s t) ?_ ?_
  · intro w s t
    rw [baseH_split x.val x.property, baseH_split y.val y.property, PiLp.sub_apply,
      PiLp.sub_apply, mul_sub (w ^ 2), Complex.sub_re]
    unfold fixedPart oscPart
    ring
  · by_cases he : planar x.val = planar y.val
    · exact Or.inr ⟨by rw [he, sub_self], by rw [he, sub_self], swing_separates x y he hp hm hne⟩
    exact Or.inl (disk_inequalities.1 _ _ (planar_bound x) (planar_bound y) he)

/-- Tangent clause of Proposition 3.3 with the same representative. -/
theorem baseH_tangent_signs (x : Sphere) (hg : G (unitPoint x) ≠ 0) (X : Rn 4) (hn : X ≠ 0)
    (ho : ⟪x.val, X⟫ = 0) : both_signs (fun v => fderiv ℝ (fun y => baseH y v) x.val X) := by
  let d := fderiv ℝ planar x.val X
  refine signs_of_phase _ (fderiv ℝ P (planar x.val) d) (fderiv ℝ diskMap (planar x.val) d)
    (fun s t => fderiv ℝ (fun y => swing y s t) x.val X)
    (baseH_tangent x.val X x.property ho) ?_
  by_cases hd : d = 0
  · refine Or.inr ⟨by rw [hd, map_zero], by rw [hd, map_zero], ?_⟩
    intro hs
    exact hn (swing_deriv_imp x.val X x.property (mt (osc_eq_zero_iff x).mp hg) hs)
  exact Or.inl (disk_inequalities.2 _ (planar_bound x) (planar_regular x hg) d hd)

end FourDimensions.Internal
end
end
