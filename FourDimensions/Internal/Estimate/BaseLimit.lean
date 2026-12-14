module

public import FourDimensions.Internal.Estimate.Family
public import FourDimensions.Internal.Estimate.Secant
public import FourDimensions.Internal.Limits.Convergence
public import FourDimensions.Internal.Limits.Smooth
public import FourDimensions.Internal.Geometry.BaseProof

/-! # Localization on one exceptional circle in Proposition 3.1 -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

open scoped RealInnerProductSpace

private lemma unit_nonzero (x : Sphere) : x.val ≠ 0 := (unitPoint x).property

private lemma family_zero (x : Rn 4) (hx : x ≠ 0) (v : Rn 4) :
    diagH (originalFamily (0,0)) x v = baseH x v := by
  apply diagH_congr (g := homogeneous)
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  exact (original_family_base ⟨y,hy⟩).trans (homogeneous_agrees ⟨y,hy⟩).symm

private lemma original_diagonal (a : Param) (x : Sphere) (v : Rn 4) :
    diagH (originalFamily (Real.sqrt a.val, 1 / Real.log a.val)) x.val v =
      diagH (logProfile a) x.val v := by
  apply diagH_congr
  filter_upwards [isOpen_ne.mem_nhds (unit_nonzero x)] with y hy
  exact original_family_eq a y hy

private lemma chord_tangent {l : Filter ℕ} [l.NeBot] {x y : ℕ → Sphere} {a : Sphere} {d : Rn 4}
    (hx : Tendsto (fun n => (x n).val) l (𝓝 a.val))
    (hy : Tendsto (fun n => (y n).val) l (𝓝 a.val))
    (hd : Tendsto (fun n => ‖(x n).val - (y n).val‖⁻¹ • ((x n).val - (y n).val)) l (𝓝 d)) :
    ⟪a.val,d⟫ = 0 := by
  have ht := (hx.add hy).inner (𝕜 := ℝ) hd
  have he : ⟪a.val + a.val,d⟫ = 0 := by
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_))
    simp only [inner_smul_right, inner_add_left, inner_sub_right,
      real_inner_self_eq_norm_sq, (x i).property, (y i).property]
    rw [real_inner_comm (y i).val (x i).val]
    ring
  rw [inner_add_left] at he
  linarith

/-- The first compactness argument. Use oriented representatives so that an
antipodal limit is excluded, while distinct points of a single fibre are retained. -/
theorem base_limit_exception (U : Ultrafilter ℕ) (a : ℕ → Param) (x y : ℕ → Sphere)
    (ε : ℕ → ℝ) (ha : Tendsto (fun n => (a n).val) atTop (𝓝 0))
    (hu : (U : Filter ℕ) ≤ atTop) (he : Tendsto ε (U : Filter ℕ) (𝓝 0))
    (X Y : Sphere) (hx : Tendsto (fun n => (x n).val) (U : Filter ℕ) (𝓝 X.val))
    (hy : Tendsto (fun n => (y n).val) (U : Filter ℕ) (𝓝 Y.val))
    (hne : ∀ i, (x i).val ≠ (y i).val)
    (hor : ∀ i, ‖(x i).val - (y i).val‖ ≤ ‖(x i).val + (y i).val‖)
    (hs : ∀ i, ∀ v ∈ cone, diagH (logProfile (a i)) (x i).val v -
      diagH (logProfile (a i)) (y i).val v ≤ ε i * ‖v‖^2 * ‖(x i).val - (y i).val‖) :
    same_exception X Y := by
  let F (v : Rn 4) (p : ℝ × ℝ) (z : Rn 4) := diagH (originalFamily p) z v
  let t (i : ℕ) := (Real.sqrt (a i).val, 1 / Real.log (a i).val)
  have ht := (original_params_tendsto a ha).mono_left hu
  have hv (v : Rn 4) (h : v ∈ cone) : ∀ᶠ i in (U : Filter ℕ),
      F v (t i) (x i).val - F v (t i) (y i).val ≤ ε i * ‖v‖^2 * ‖(x i).val - (y i).val‖ := by
    apply Eventually.of_forall
    intro i
    dsimp only [F,t]
    rw [original_diagonal, original_diagonal]
    exact hs _ v h
  have he' (v : Rn 4) : Tendsto (fun i => ε i * ‖v‖^2) (U : Filter ℕ) (𝓝 0) := by
    simpa using he.mul_const (‖v‖^2)
  by_cases eq : X.val = Y.val
  · have hxy : X = Y := Subtype.ext eq
    subst Y
    suffices hg : G (unitPoint X) = 0 from ⟨hg, hg, rfl⟩
    by_contra hg
    obtain ⟨d, hd, hd'⟩ := chord_limit U (Eventually.of_forall hne)
    have hn : d ≠ 0 := norm_ne_zero_iff.mp (by rw [hd]; norm_num)
    obtain ⟨v, hvc, hpos⟩ :=
      (baseH_tangent_signs X hg d hn (chord_tangent hx hy hd')).1
    have hreg : ContDiffAt ℝ 1 (Function.uncurry (F v)) ((0,0),X.val) := by
      apply family_diagH (F := originalFamily) 1
      apply original_smooth (0,0) X.val (unit_nonzero X) 3
      right
      have hG : pOrig X.val ^ 2 + tOrig X.val ^ 2 ≠ 0 :=
        (original_G (unitPoint X)).trans_ne hg
      dsimp
      linarith [lt_of_le_of_ne (by positivity : 0 ≤ pOrig X.val ^ 2 + tOrig X.val ^ 2) hG.symm]
    have hneg := tangent_limit ht hx hy (he' v) (Eventually.of_forall hne) hd' hreg (hv v hvc)
    have heq : F v (0,0) =ᶠ[𝓝 X.val] fun z => baseH z v := by
      filter_upwards [isOpen_ne.mem_nhds (unit_nonzero X)] with z hz
      exact family_zero z hz v
    rw [heq.fderiv_eq (𝕜 := ℝ)] at hneg
    exact hpos.not_ge hneg
  · have hanti : X.val ≠ -Y.val := by
      have h := le_of_tendsto_of_tendsto (hx.sub hy).norm (hx.add hy).norm (Eventually.of_forall hor)
      intro hy'
      rw [hy', neg_add_cancel, norm_zero] at h
      exact eq (hy'.trans (sub_eq_zero.mp (norm_le_zero_iff.mp h)))
    by_contra h
    obtain ⟨v, hvc, hpos⟩ := (baseH_pair_signs X Y eq hanti h).1
    have hc (Z : Sphere) : ContinuousAt (Function.uncurry (F v)) ((0,0),Z.val) :=
      (family_diagH (F := originalFamily) 0
        (original_smooth (0,0) Z.val (unit_nonzero Z) 2 (Or.inl rfl)) v).continuousAt
    have hneg := pair_limit ht hx hy (he' v) (hc X) (hc Y) (hv v hvc)
    dsimp only [F] at hneg
    rw [family_zero _ (unit_nonzero X), family_zero _ (unit_nonzero Y)] at hneg
    exact hpos.not_ge hneg

end FourDimensions.Internal
end
end

