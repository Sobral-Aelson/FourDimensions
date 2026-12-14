module

public import FourDimensions.Internal.Log.Cap
public import FourDimensions.Internal.Periodic.Cover
public import FourDimensions.Internal.Operator.Inverse
public import FourDimensions.Internal.Operator.Slope

/-! # Smooth extension at a projective class -/

public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
private lemma cap_gap (x : Sphere) {j : Rn 4 → E} {b : ℝ} (hb : 0 < b)
    (hl : ∀ x y : Sphere, b * projectiveDist x y ≤ ‖j x.val - j y.val‖) :
    ∀ᶠ w in 𝓝 (0 : ↥(capSpace x)), b * ‖w - 0‖ ≤
      ‖(j ∘ cap x) w - (j ∘ cap x) 0‖ := by
  have hball := Metric.ball_mem_nhds (0 : ↥(capSpace x)) zero_lt_one
  have ht := ((cap_smooth x).contDiffAt hball).continuousAt
  have hd : ‖cap x 0 - x.val‖ < ‖cap x 0 + x.val‖ := by
    rw [cap_zero, sub_self, norm_zero, ← two_smul ℝ, norm_smul, x.property]
    norm_num
  filter_upwards [hball, (ht.sub continuousAt_const).norm.eventually_lt
    (ht.add continuousAt_const).norm hd] with w hw hle
  have h := hl ⟨cap x w, cap_unit x w hw⟩ x
  change b * min ‖cap x w-x.val‖ ‖cap x w+x.val‖ ≤ _ at h
  change ‖cap x w - x.val‖ < ‖cap x w + x.val‖ at hle
  rw [min_eq_left hle.le] at h
  rw [Function.comp_apply, Function.comp_apply, cap_zero, sub_zero]
  exact (mul_le_mul_of_nonneg_left (cap_bound x w) hb.le).trans h

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
private lemma cap_lift (x : Sphere) {j : Rn 4 → E}
    (he : ∀ x y : Sphere, x.val = -y.val → j x.val = j y.val)
    {b : ℝ} (hb : 0 < b) (hl : ∀ x y : Sphere, b * projectiveDist x y ≤ ‖j x.val - j y.val‖)
    {P : E → Prop} (hP : ∀ᶠ w in 𝓝 (0 : ↥(capSpace x)), P (j (cap x w))) :
    ∀ᶠ z in 𝓝 (j x.val), z ∈ range (fun y : Sphere => j y.val) → P z := by
  obtain ⟨δ,hδ,hV⟩ := Metric.mem_nhds_iff.mp hP
  have hpos := mul_pos hb (lt_min hδ zero_lt_one)
  filter_upwards [Metric.ball_mem_nhds (j x.val) hpos] with z hz
  rintro ⟨y,rfl⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hd : projectiveDist y x < min δ 1 := by
    exact lt_of_mul_lt_mul_left ((hl y x).trans_lt hz) hb.le
  have hy : ∃ u : Sphere, j u.val = j y.val ∧ ‖u.val - x.val‖ < min δ 1 := by
    rcases min_lt_iff.mp hd with h|h
    · exact ⟨y,rfl,h⟩
    let u : Sphere := ⟨-y.val,(norm_neg _).trans y.property⟩
    refine ⟨u, he u y rfl, ?_⟩
    change ‖-y.val - x.val‖ < _
    rwa [← neg_add', norm_neg]
  obtain ⟨u,heq,hu⟩ := hy
  obtain ⟨v,_,hv⟩ := cap_covers x u (lt_min_iff.mp hu).2
  have hlt := cap_bound x v
  rw [hv] at hlt
  change P (j y.val)
  rw [← heq, ← hv]
  exact hV (show v ∈ Metric.ball 0 δ by
    rw [Metric.mem_ball, dist_zero_right]
    exact hlt.trans_lt (lt_min_iff.mp hu).1)

/-- A smooth representative at one unit vector, agreeing on every nearby
projective class, with the prescribed ambient derivative bound. -/
theorem sphere_patch {L : E → ℝ} (h : SlopeControl L)
    {j : Rn 4 → E} (hj : ∀ x : Sphere, ContDiffAt ℝ ∞ j x.val)
    (he : ∀ x y : Sphere, x.val = -y.val → j x.val = j y.val)
    {b : ℝ} (hb : 0 < b) (hl : ∀ x y : Sphere, b * projectiveDist x y ≤ ‖j x.val - j y.val‖)
    {f : E → ℝ} {g : Rn 4 → ℝ} (hg : ∀ x : Sphere, ContDiffAt ℝ ∞ g x.val)
    (hmatch : ∀ x : Sphere, f (j x.val) = g x.val) {κ : ℝ} (hp : 0 < κ)
    (hs : ∀ x y : Sphere, f (j x.val) - f (j y.val) ≤ κ * L (j x.val - j y.val))
    (x : Sphere) :
    ∃ F : E → ℝ, (∃ u ∈ 𝓝 (j x.val), IsOpen u ∧ ContDiffOn ℝ ∞ F u) ∧
      (∀ v, fderiv ℝ F (j x.val) v ≤ κ * L v) ∧
      ∀ᶠ z in 𝓝 (j x.val), z ∈ range (fun y : Sphere => j y.val) → F z = f z := by
  let U := Metric.ball (0 : ↥(capSpace x)) 1
  have hu : IsOpen U := Metric.isOpen_ball
  have hx : (0 : ↥(capSpace x)) ∈ U := Metric.mem_ball_self zero_lt_one
  have hc := cap_smooth x
  have hj' : ContDiffOn ℝ ∞ (j ∘ cap x) U := by
    intro w hw
    exact (hj ⟨cap x w,cap_unit x w hw⟩).comp_contDiffWithinAt w (hc w hw)
  have hg' : ContDiffOn ℝ ∞ (g ∘ cap x) U := by
    intro w hw
    exact (hg ⟨cap x w,cap_unit x w hw⟩).comp_contDiffWithinAt w (hc w hw)
  have h₀ := hu.mem_nhds hx
  have hd := (hj'.contDiffAt h₀).differentiableAt (by simp)
  have hi := inj_fderiv_of_local_lower hd hb (cap_gap x hb hl)
  obtain ⟨l,hl',hdom⟩ := h.tangent_extension hp.le hd
    ((hg'.contDiffAt h₀).differentiableAt (by simp)) hi (by
      filter_upwards [h₀] with w hw
      let y : Sphere := ⟨cap x w, cap_unit x w hw⟩
      simp only [Function.comp_apply, cap_zero]
      change g y.val - g x.val ≤ κ * L (j y.val - j x.val)
      rw [← hmatch y, ← hmatch x]
      exact hs y x)
  obtain ⟨F,hF,heq,hjF⟩ := smooth_patch hu hx hj' hg' hi l hl'
  rw [Function.comp_apply, cap_zero] at hF heq
  refine ⟨F,hF,by rwa [heq],cap_lift x he hb hl ?_⟩
  filter_upwards [h₀,hjF] with w hw hw'
  exact hw'.trans (hmatch ⟨cap x w,cap_unit x w hw⟩).symm

end FourDimensions.Internal
end
end

