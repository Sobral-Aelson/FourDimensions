module

public import FourDimensions.Internal.Stage.GaussianProfile
import FourDimensions.Internal.Rational.Linearization

/-! # Supremum estimates for positive shifts on the whole space -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace FourDimensions.Internal

variable {n : ℕ} {u : Rn n → ℝ} {κ K : ℝ}

private theorem quadratic_hessian (x : Rn n) :
    fderiv ℝ (fderiv ℝ (fun y : Rn n => ‖y‖ ^ 2)) x =
      (2 • (innerSL ℝ (E := Rn n)) : Rn n →L[ℝ] Rn n →L[ℝ] ℝ) := by
  rw [fderiv_norm_sq]
  let T : Rn n →L[ℝ] Rn n →L[ℝ] ℝ := 2 • (innerSL ℝ (E := Rn n))
  exact T.fderiv

private theorem quadratic_maximum (hu : Continuous u) {B : ℝ} (hb : ∀ x, u x ≤ B)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ p, ∀ x, u x - δ * ‖x‖ ^ 2 ≤ u p - δ * ‖p‖ ^ 2 := by
  have ht : Tendsto (fun x : Rn n => δ * ‖x‖ ^ 2) (cocompact (Rn n)) atTop :=
    ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp
      tendsto_norm_cocompact_atTop).const_mul_atTop hδ
  apply (hu.sub (continuous_const.mul (continuous_norm.pow 2))).exists_forall_ge
  apply tendsto_atBot.mpr
  intro a
  filter_upwards [ht.eventually (eventually_ge_atTop (B - a))] with x hx
  exact sub_le_comm.mp ((sub_le_sub_right (hb x) a).trans hx)

variable (L : (Rn n →L[ℝ] Rn n →L[ℝ] ℝ) →L[ℝ] ℝ)
  (hL : ∀ D : Rn n →L[ℝ] Rn n →L[ℝ] ℝ, (∀ a b, D a b = D b a) →
    (∀ v, D v v ≤ 0) → L D ≤ 0)

include hL

private theorem shifted_upper_bound (hu : ContDiff ℝ 2 u) {B : ℝ}
    (hb : ∀ x, u x ≤ B) (hk : 0 < κ)
    (hr : ∀ x, -K ≤ L (fderiv ℝ (fderiv ℝ u) x) - κ * u x) (x : Rn n) :
    κ * u x ≤ K := by
  let q := fun y : Rn n => ‖y‖ ^ 2
  let J : Rn n →L[ℝ] Rn n →L[ℝ] ℝ := 2 • (innerSL ℝ (E := Rn n))
  have hq : ContDiff ℝ 2 q := contDiff_id.norm_sq ℝ
  have hlim : Tendsto (fun δ : ℝ => K + δ * (L J + κ * ‖x‖ ^ 2)) (𝓝[>] 0) (𝓝 K) := by
    simpa only [id_eq,zero_mul,add_zero] using
      (tendsto_const_nhds (x := K)).add
        ((tendsto_nhdsWithin_of_tendsto_nhds (a := (0 : ℝ)) (s := Ioi 0)
          tendsto_id).mul_const (L J + κ * ‖x‖ ^ 2))
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hd : 0 < δ := hδ
  obtain ⟨p,hp⟩ := quadratic_maximum hu.continuous hb hd
  have hh : ContDiffAt ℝ 2 (u + (-δ) • q) p :=
    (hu.add (hq.const_smul (-δ))).contDiffAt
  have hm : IsLocalMax (u + (-δ) • q) p := by
    apply Eventually.of_forall
    intro y
    change u y + -δ * ‖y‖ ^ 2 ≤ u p + -δ * ‖p‖ ^ 2
    simpa only [neg_mul, ← sub_eq_add_neg] using hp y
  have hl := hL _ (hh.isSymmSndFDerivAt (by simp)) (hessian_nonpos_max hh hm)
  have hj : fderiv ℝ (fderiv ℝ q) p = J := quadratic_hessian p
  rw [(line_jet hu.contDiffAt hq.contDiffAt (-δ)).2, hj, map_add, map_smul, smul_eq_mul] at hl
  have hp' : u x - δ * ‖x‖ ^ 2 ≤ u p :=
    (hp x).trans (sub_le_self _ (mul_nonneg hd.le (sq_nonneg _)))
  linarith only [hl,hr p,mul_le_mul_of_nonneg_left hp' hk.le]

/-- On the whole Euclidean space a bounded C² function satisfies the
shifted maximum estimate, even when the supremum is not attained.
Only the sign of the contraction on symmetric negative semidefinite
forms is needed. -/
theorem constant_shift_bound (hu : ContDiff ℝ 2 u) {B : ℝ}
    (hb : ∀ x, |u x| ≤ B) (hk : 0 < κ)
    (hr : ∀ x, |L (fderiv ℝ (fderiv ℝ u) x) - κ * u x| ≤ K) (x : Rn n) :
    κ * |u x| ≤ K := by
  have hp := shifted_upper_bound L hL hu (fun y => (le_abs_self _).trans (hb y)) hk
    (fun y => (abs_le.mp (hr y)).1) x
  have hn (y : Rn n) : -K ≤ L (fderiv ℝ (fderiv ℝ (-u)) y) - κ * (-u) y := by
    have hd : fderiv ℝ (-u) = -(fderiv ℝ u) := funext fun _ => fderiv_neg
    rw [hd, fderiv_neg, map_neg L (fderiv ℝ (fderiv ℝ u) y), Pi.neg_apply, mul_neg]
    linarith only [(abs_le.mp (hr y)).2]
  have hm := shifted_upper_bound L hL hu.neg (fun y => (neg_le_abs _).trans (hb y)) hk hn x
  rw [mul_neg] at hm
  rw [← abs_of_pos hk, ← abs_mul]
  exact abs_le.mpr ⟨neg_le.mp hm,hp⟩

end FourDimensions.Internal
end
end
