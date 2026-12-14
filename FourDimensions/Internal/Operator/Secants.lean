module

public import FourDimensions.Internal.Operator.Support
public import FourDimensions.Statements.Criterion

/-! # Projected secants and the prescribed values in Proposition 2.1

The original two-point bound and the two one-point bounds give a common
strict slope on the projected image with the origin adjoined. Compactness
is used only for the one-point bounds and allows the empty domain.
-/

public section
noncomputable section
set_option autoImplicit false
open Set
namespace FourDimensions.Internal

/-- The support function is 1-Lipschitz on the entire matrix space. -/
theorem support_lipschitz (W : Submodule ℝ Sym) (hw : ∀ Z ∈ W, tr Z = 0) :
    LipschitzWith 1 (supportMax W) := by
  have h (M N : Sym) : supportMax W M - supportMax W N ≤ ‖M - N‖ := by
    have he := support_add_le W hw (M - N) N
    rw [sub_add_cancel] at he
    exact (sub_le_iff_le_add.mpr he).trans (support_upper W hw (M - N))
  apply LipschitzWith.mk_one
  intro M N
  rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  exact ⟨h M N, (h N M).trans_eq (norm_sub_rev _ _)⟩

private lemma projection_estimate (W : Submodule ℝ Sym) (hw : ∀ Z ∈ W, tr Z = 0) (M : Sym) :
    supportMax W M + supportMax W (-M) ≤ 2 * ‖project W M‖ := by
  have h₁ := support_upper W hw (project W M)
  have h₂ := support_upper W hw (-(project W M).val)
  rw [Submodule.norm_coe] at h₁
  rw [norm_neg, Submodule.norm_coe] at h₂
  rw [support_decompose W hw M, support_decompose W hw (-M), tr_neg, map_neg,
    Submodule.coe_neg]
  linarith only [h₁, h₂]

private lemma slope_of_gap (W : Submodule ℝ Sym) (hw : ∀ Z ∈ W, tr Z = 0)
    (M : Sym) {c : ℝ} (hc : 0 < c) (h : c * ‖M‖ ≤ supportMax W M) :
    -(tr M / 4) ≤ (1 - c) * supportMax W (project W M) := by
  have hu := support_upper W hw (project W M)
  rw [Submodule.norm_coe] at hu
  have hπ : ‖project W M‖ ≤ ‖M‖ := (normalSpace W).norm_orthogonalProjectionOnto_apply_le M
  rw [support_decompose W hw M] at h
  linarith only [h, mul_le_mul_of_nonneg_left (hu.trans hπ) hc.le]

variable {X : Type*} [MetricSpace X] [CompactSpace X]

private lemma origin_gap (W : Submodule ℝ Sym) (hw : ∀ Z ∈ W, tr Z = 0)
    (H : X → Sym) (hH : Continuous H)
    (h : ∀ x, 0 < supportMax W (H x) ∧ 0 < supportMax W (-H x)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ * ‖H x‖ ≤ min (supportMax W (H x)) (supportMax W (-H x)) := by
  let f := fun x => min (supportMax W (H x)) (supportMax W (-H x)) / (‖H x‖ + 1)
  have hd (x : X) : 0 < ‖H x‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hs := (support_lipschitz W hw).continuous
  have hf : Continuous f :=
    ((hs.comp hH).min (hs.comp hH.neg)).div (hH.norm.add continuous_const) (fun x => (hd x).ne')
  have hp (x : X) : 0 < f x := div_pos (lt_min (h x).1 (h x).2) (hd x)
  obtain ⟨δ, hδ, hm⟩ := isCompact_univ.exists_forall_le' hf.continuousOn (fun x _ => hp x)
  refine ⟨δ, hδ, fun x => ?_⟩
  have h₁ := (le_div_iff₀ (hd x)).mp (hm x (mem_univ _))
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le).trans h₁

private lemma joint_gap (W : Submodule ℝ Sym) (hw : ∀ Z ∈ W, tr Z = 0)
    (H : X → Sym) (hH : Continuous H) {b L : ℝ} (hb : 0 < b) (hL : 0 < L)
    (hp : ∀ x, 0 < supportMax W (H x) ∧ 0 < supportMax W (-H x))
    (h : ∀ x y, b * dist x y ≤ supportMax W (H x - H y))
    (hl : ∀ x y, ‖H x - H y‖ ≤ L * dist x y) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ M ∈ insert 0 (range H), ∀ N ∈ insert 0 (range H),
      c * ‖M - N‖ ≤ supportMax W (M - N) := by
  obtain ⟨δ, hδ, hd⟩ := origin_gap W hw H hH hp
  let c := min (1 / 2 : ℝ) (min δ (b / L))
  have hc : 0 < c := lt_min (by norm_num) (lt_min hδ (div_pos hb hL))
  have hcδ : c ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hcb : c ≤ b / L := (min_le_right _ _).trans (min_le_right _ _)
  have hz (x : X) := (mul_le_mul_of_nonneg_right hcδ (norm_nonneg (H x))).trans (hd x)
  refine ⟨c, hc, lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
  rintro M (rfl | ⟨x, rfl⟩) N (rfl | ⟨y, rfl⟩)
  · rw [sub_self, norm_zero, mul_zero, support_zero W hw]
  · rw [zero_sub, norm_neg]
    exact (hz y).trans (min_le_right _ _)
  · rw [sub_zero]
    exact (hz x).trans (min_le_left _ _)
  · calc
      c * ‖H x - H y‖ ≤ c * (L * dist x y) := mul_le_mul_of_nonneg_left (hl x y) hc.le
      _ = c * L * dist x y := (mul_assoc _ _ _).symm
      _ ≤ b * dist x y := mul_le_mul_of_nonneg_right ((le_div_iff₀ hL).mp hcb) dist_nonneg
      _ ≤ supportMax W (H x - H y) := h x y

/-- Projected separation, avoidance of zero and strict slope of the prescribed values
on the projected image with zero adjoined. The same lower bound applies to all pairs. -/
theorem secant_data (W : Submodule ℝ Sym) (hw : ∀ Z ∈ W, tr Z = 0)
    (H : X → Sym) (hH : Continuous H) (hc : criterion W H)
    (hl : ∃ L : ℝ, 0 < L ∧ ∀ x y, ‖H x - H y‖ ≤ L * dist x y) :
    let j := (project W) ∘ H
    (∃ b : ℝ, 0 < b ∧ ∀ x y, b * dist x y ≤ ‖j x - j y‖) ∧
    (0 : ↥(normalSpace W)) ∉ range j ∧
    ∃ (f : ↥(normalSpace W) → ℝ) (κ : ℝ), 0 < κ ∧ κ < 1 ∧ f 0 = 0 ∧
      (∀ x, f (j x) = -(tr (H x) / 4)) ∧
      ∀ x ∈ insert 0 (range j), ∀ y ∈ insert 0 (range j),
        f x - f y ≤ κ * supportMax W (↑(x - y) : Sym) := by
  intro j
  obtain ⟨b, hb, hpair, hpoint⟩ := hc
  obtain ⟨L, hL, hLip⟩ := hl
  have hp (x : X) : 0 < supportMax W (H x) ∧ 0 < supportMax W (-H x) := by
    obtain ⟨u, v, hu, hu', hv, hv'⟩ := hpoint x
    rw [(support_attained W hw _).unique hu, (support_attained W hw _).unique hv]
    exact ⟨hu', hv'⟩
  have h (x y : X) : b * dist x y ≤ supportMax W (H x - H y) := by
    obtain ⟨m, hm, he⟩ := hpair x y
    exact he.trans_eq (hm.unique (support_attained W hw _))
  have hj (x y : X) : b * dist x y ≤ ‖j x - j y‖ := by
    have he := projection_estimate W hw (H x - H y)
    rw [map_sub, neg_sub] at he
    have hy := h y x
    rw [dist_comm] at hy
    change b * dist x y ≤ ‖project W (H x) - project W (H y)‖
    linarith only [he, hy, h x y]
  have hz : (0 : ↥(normalSpace W)) ∉ range j := by
    rintro ⟨x, hx⟩
    have he := projection_estimate W hw (H x)
    change supportMax W (H x) + supportMax W (-H x) ≤ 2 * ‖j x‖ at he
    have hz : ‖j x‖ = 0 := norm_eq_zero.mpr hx
    rw [hz, mul_zero] at he
    exact (add_pos (hp x).1 (hp x).2).not_ge he
  have hi : Function.Injective j := by
    intro x y he
    have hd := hj x y
    have hn : ‖j x - j y‖ = 0 := norm_eq_zero.mpr (sub_eq_zero.mpr he)
    rw [hn] at hd
    exact dist_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hd hb) dist_nonneg)
  let f := Function.extend j (fun x => -(tr (H x) / 4)) (fun _ => (0 : ℝ))
  have fz : f 0 = 0 := Function.extend_apply' _ _ _ hz
  have fj (x : X) : f (j x) = -(tr (H x) / 4) := hi.extend_apply _ _ x
  have lift (x : ↥(normalSpace W)) (hx : x ∈ insert 0 (range j)) :
      ∃ M ∈ insert 0 (range H), x = project W M ∧ f x = -(tr M / 4) := by
    rcases hx with rfl | ⟨y, rfl⟩
    · refine ⟨0, mem_insert _ _, (map_zero _).symm, ?_⟩
      rw [fz, tr_zero, zero_div, neg_zero]
    · exact ⟨H y, mem_insert_of_mem _ (mem_range_self y), rfl, fj y⟩
  obtain ⟨c, hcp, hcl, hgap⟩ := joint_gap W hw H hH hb hL hp h hLip
  refine ⟨⟨b, hb, hj⟩, hz, f, 1 - c, sub_pos.mpr hcl, sub_lt_self _ hcp, fz, fj, ?_⟩
  intro x hx y hy
  obtain ⟨M, hM, ex, fx⟩ := lift x hx
  obtain ⟨N, hN, ey, fy⟩ := lift y hy
  rw [fx, fy, ex, ey, ← map_sub]
  have hs := slope_of_gap W hw (M - N) hcp (hgap M hM N hN)
  rw [tr_sub] at hs
  linarith only [hs]

end FourDimensions.Internal
end
end
