module

public import FourDimensions.Statements.ChartMetric
public import FourDimensions.Internal.Stage.ChartLift
public import FourDimensions.Internal.Rational.HolderSpace
import FourDimensions.Internal.Stage.LocalHolder
import FourDimensions.Internal.Operator.Charts

/-! # Uniform Hölder estimates for chart transport with fixed supports -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff Manifold

namespace FourDimensions.Internal

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

private def LocalChartBound (e : OpenPartialHomeomorph X Y) : Prop :=
  ∀ x ∈ e.source, ∃ U ∈ 𝓝 x, U ⊆ e.source ∧ ∃ L : ℝ, 0 < L ∧
    ∀ y ∈ U, ∀ z ∈ U, dist (e y) (e z) ≤ L * dist y z

/-- A single radius works on the entire compact set. Only one endpoint
has to belong to that set. -/
private theorem compact_chart_bound {e : OpenPartialHomeomorph X Y}
    (hl : LocalChartBound e) {S : Set X} (hc : IsCompact S) (hs : S ⊆ e.source) :
    ∃ r L : ℝ, 0 < r ∧ 0 < L ∧ ∀ x ∈ S, ∀ y, dist x y < r →
      x ∈ e.source ∧ y ∈ e.source ∧ dist (e x) (e y) ≤ L * dist x y := by
  let P := fun V : Set X =>
    ∃ r L : ℝ, 0 < r ∧ 0 < L ∧ ∀ x ∈ V, ∀ y, dist x y < r →
      x ∈ e.source ∧ y ∈ e.source ∧ dist (e x) (e y) ≤ L * dist x y
  refine hc.induction_on (p := P) ⟨1,1,zero_lt_one,zero_lt_one,fun _ h => h.elim⟩ ?_ ?_ ?_
  · rintro _ _ hsub ⟨r,L,hr,hL,h⟩
    exact ⟨r,L,hr,hL,fun x hx => h x (hsub hx)⟩
  · rintro _ _ ⟨r,L,hr,hL,h⟩ ⟨s,K,hs,hK,k⟩
    refine ⟨min r s,max L K,lt_min hr hs,lt_max_of_lt_left hL,?_⟩
    rintro x (hx | hx) y hy
    · obtain ⟨a,b,c⟩ := h x hx y (lt_min_iff.mp hy).1
      exact ⟨a,b,c.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)⟩
    · obtain ⟨a,b,c⟩ := k x hx y (lt_min_iff.mp hy).2
      exact ⟨a,b,c.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩
  intro p hp
  obtain ⟨U,hU,hsub,L,hL,h⟩ := hl p (hs hp)
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨ball p (r/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hr)),
    r/2,L,half_pos hr,hL,?_⟩
  intro x hx y hy
  have hxU := hrU (mem_ball.mpr ((mem_ball.mp hx).trans (half_lt_self hr)))
  have hyU : y ∈ U := by
    apply hrU
    rw [mem_ball]
    exact (dist_triangle_left y p x).trans_lt
      ((add_lt_add hy (mem_ball.mp hx)).trans_eq (add_halves r))
  exact ⟨hsub hxU,hsub hyU,h x hxU y hyU⟩

/-- Local source bounds give global control after restricting the support to a
fixed compact subset of the target. The ambient spaces need not be compact. -/
private theorem chartPull_bound_of_local (α : Ioo (0 : ℝ) 1)
    {e : OpenPartialHomeomorph X Y} (hl : LocalChartBound e)
    {K : Set Y} (hK : IsCompact K) (hsub : K ⊆ e.target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, 0 ≤ M → ∀ g : Y → ℝ, tsupport g ⊆ K →
      (∀ y, ‖g y‖ ≤ M) → (∀ y z, ‖g y - g z‖ ≤ M * dist y z ^ α.val) →
      (∀ x, ‖chartPull e g x‖ ≤ C * M) ∧
      ∀ x y, ‖chartPull e g x - chartPull e g y‖ ≤ C * M * dist x y ^ α.val := by
  have hc := hK.image_of_continuousOn (e.continuousOn_symm.mono hsub)
  have hs : e.symm '' K ⊆ e.source := by
    rintro _ ⟨y,hy,rfl⟩
    exact e.map_target (hsub hy)
  obtain ⟨r,L,hr,hL,hpair⟩ := compact_chart_bound hl hc hs
  let C := max 1 (max (L ^ α.val) (2 / r ^ α.val))
  have hc₁ : 1 ≤ C := le_max_left _ _
  have hc₀ : 0 ≤ C := zero_le_one.trans hc₁
  refine ⟨C,hc₀,?_⟩
  intro M hM g hg hb hd
  have hb' (x : X) : ‖chartPull e g x‖ ≤ M := by
    by_cases hx : x ∈ e.source
    · rw [chartPull_of_mem e g hx]
      exact hb _
    · rw [chartPull_of_notMem e g hx,norm_zero]
      exact hM
  have hp (x : X) (hx : x ∈ tsupport (chartPull e g)) (y : X) :
      ‖chartPull e g x - chartPull e g y‖ ≤ C * M * dist x y ^ α.val := by
    rcases lt_or_ge (dist x y) r with h | h
    · obtain ⟨hx',hy',hdist⟩ := hpair x (tsupport_chartPull_subset hK hsub hg hx) y h
      rw [chartPull_of_mem e g hx',chartPull_of_mem e g hy']
      apply (hd _ _).trans
      apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist
        α.property.1.le) hM).trans
      rw [Real.mul_rpow hL.le dist_nonneg,← mul_assoc,mul_comm M]
      have hLC : L ^ α.val ≤ C := le_max_of_le_right (le_max_left _ _)
      gcongr
    · have hdiv : 2 / r ^ α.val ≤ C := le_max_of_le_right (le_max_right _ _)
      have hsmall : 2 ≤ C * r ^ α.val :=
        (div_le_iff₀ (Real.rpow_pos_of_pos hr α.val)).mp hdiv
      calc
        _ ≤ M + M := (norm_sub_le _ _).trans (add_le_add (hb' x) (hb' y))
        _ = 2 * M := (two_mul M).symm
        _ ≤ C * r ^ α.val * M := mul_le_mul_of_nonneg_right hsmall hM
        _ ≤ C * dist x y ^ α.val * M := by
          have hr' := Real.rpow_le_rpow hr.le h α.property.1.le
          gcongr
        _ = _ := mul_right_comm _ _ _
  refine ⟨fun x => (hb' x).trans (le_mul_of_one_le_left hM hc₁),fun x y => ?_⟩
  by_cases hx : x ∈ tsupport (chartPull e g)
  · exact hp x hx y
  by_cases hy : y ∈ tsupport (chartPull e g)
  · rw [norm_sub_rev,dist_comm]
    exact hp y hy x
  rw [image_eq_zero_of_notMem_tsupport hx,image_eq_zero_of_notMem_tsupport hy,
    sub_self,norm_zero]
  positivity

variable {n : ℕ} [ChartedSpace (Rn n) X] {e : OpenPartialHomeomorph X (Rn n)}

/-- Control of the extension by zero from coordinates to the manifold. -/
theorem chartPull_bound (α : Ioo (0 : ℝ) 1) (hm : chart_metric (n := n) (X := X))
    (he : e ∈ atlas (Rn n) X) {K : Set (Rn n)} (hK : IsCompact K) (hsub : K ⊆ e.target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, 0 ≤ M → ∀ g : Rn n → ℝ, tsupport g ⊆ K →
      (∀ y, ‖g y‖ ≤ M) → (∀ y z, ‖g y - g z‖ ≤ M * dist y z ^ α.val) →
      (∀ x, ‖chartPull e g x‖ ≤ C * M) ∧
      ∀ x y, ‖chartPull e g x - chartPull e g y‖ ≤ C * M * dist x y ^ α.val := by
  apply chartPull_bound_of_local α _ hK hsub
  intro x hx
  obtain ⟨U,hU,hs,_,L,_,hL,h⟩ := hm e he x hx
  refine ⟨U,hU,hs,L,hL,fun y hy z hz => ?_⟩
  rw [dist_eq_norm]
  exact (h y hy z hz).2

private theorem local_inverse_bound (hm : chart_metric (n := n) (X := X))
    (he : e ∈ atlas (Rn n) X) : LocalChartBound e.symm := by
  intro y hy
  obtain ⟨U,hU,hs,l,_,hl,_,h⟩ := hm e he (e.symm y) (e.map_target hy)
  refine ⟨e.target ∩ e.symm ⁻¹' U,inter_mem (e.open_target.mem_nhds hy)
    ((e.continuousAt_symm hy).preimage_mem_nhds hU),inter_subset_left,
    l⁻¹,inv_pos.mpr hl,?_⟩
  intro a ha b hb
  rw [le_inv_mul_iff₀ hl,dist_eq_norm a]
  have hd := (h _ ha.2 _ hb.2).1
  rw [e.right_inv ha.1,e.right_inv hb.1] at hd
  exact hd

variable [IsManifold 𝓘(ℝ, Rn n) ∞ X] [CompactSpace X] {ψ : X → ℝ}

private theorem scalar_holder (α : Ioo (0 : ℝ) 1) (hm : chart_metric (n := n) (X := X))
    (hψ : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) ∞ ψ) :
    ∃ q : HolderSpace α X ℝ, ∀ x, holderEval α ℝ x q = ψ x := by
  obtain ⟨L,hL,hl⟩ := manifold_lip hm hψ
  apply exists_holder_of_local
  intro x
  refine ⟨ball x (1 / 2), ball_mem_nhds x (by norm_num),L,hL.le,fun y hy z hz => ?_⟩
  have hs : dist y z ≤ 1 :=
    (dist_triangle_right y z x).trans
      ((add_le_add (mem_ball.mp hy).le (mem_ball.mp hz).le).trans (by norm_num))
  refine (hl y z).trans (mul_le_mul_of_nonneg_left ?_ hL.le)
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hs α.property.1.le α.property.2.le

omit [CompactSpace X] in
private theorem scalar_holder_product {α : Ioo (0 : ℝ) 1}
    (q w : HolderSpace α X ℝ) (hq : ∀ x, holderEval α ℝ x q = ψ x) :
    let g := fun x => ψ x * holderEval α ℝ x w
    (∀ x, ‖g x‖ ≤ 2 * ‖q‖ * ‖w‖) ∧
      ∀ x y, ‖g x - g y‖ ≤ 2 * ‖q‖ * ‖w‖ * dist x y ^ α.val := by
  intro g
  constructor
  · intro x
    dsimp only [g]
    rw [norm_mul,← hq]
    exact (mul_le_mul (holderEval_bound q x) (holderEval_bound w x) (norm_nonneg _)
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (norm_nonneg _) (by norm_num)) (norm_nonneg _))
  intro x y
  have heq : g x - g y =
      holderEval α ℝ x q * (holderEval α ℝ x w - holderEval α ℝ y w) +
        (holderEval α ℝ x q - holderEval α ℝ y q) * holderEval α ℝ y w := by
    dsimp only [g]
    rw [hq,hq]
    ring
  rw [heq]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  calc
    _ ≤ ‖q‖ * (‖w‖ * dist x y ^ α.val) + (‖q‖ * dist x y ^ α.val) * ‖w‖ :=
      add_le_add (mul_le_mul (holderEval_bound q x) (holderEval_sub w x y)
        (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (holderEval_sub q x y) (holderEval_bound w y) (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- Multiplication by a smooth cutoff followed by restriction to coordinates
and extension by zero is bounded on the global Hölder spaces. -/
theorem chart_holder_push (α : Ioo (0 : ℝ) 1) (hm : chart_metric (n := n) (X := X))
    (he : e ∈ atlas (Rn n) X) (hψ : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) ∞ ψ)
    (hsub : tsupport ψ ⊆ e.source) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ P : HolderSpace α X ℝ → HolderSpace α (Rn n) ℝ,
      (∀ w z, P (w - z) = P w - P z) ∧ (∀ w, ‖P w‖ ≤ D * ‖w‖) ∧
      ∀ w y, holderEval α ℝ y (P w) = chartPull e.symm (fun x => ψ x * holderEval α ℝ x w) y := by
  obtain ⟨q,hq⟩ := scalar_holder α hm hψ
  obtain ⟨C,hC,hc⟩ := chartPull_bound_of_local α (local_inverse_bound hm he)
    (isClosed_tsupport ψ).isCompact hsub
  let D := C * (2 * ‖q‖)
  have hD : 0 ≤ D := by
    unfold D
    positivity
  let g := fun (w : HolderSpace α X ℝ) x => ψ x * holderEval α ℝ x w
  have hex (w : HolderSpace α X ℝ) : ∃ u : HolderSpace α (Rn n) ℝ, ‖u‖ ≤ D * ‖w‖ ∧
      ∀ y, holderEval α ℝ y u = chartPull e.symm (g w) y := by
    apply (holderSpace_ball _ (mul_nonneg hD (norm_nonneg w))).mpr
    obtain ⟨hb,hd⟩ := scalar_holder_product q w hq
    unfold D
    rw [mul_assoc C]
    exact hc _ (by positivity) (g w) tsupport_mul_subset_left hb hd
  choose P hP heval using hex
  refine ⟨D,hD,P,?_,hP,heval⟩
  intro w z
  apply holderEval_ext
  intro y
  rw [map_sub,heval,heval,heval]
  by_cases hy : y ∈ e.symm.source
  · rw [chartPull_of_mem _ _ hy,chartPull_of_mem _ _ hy,chartPull_of_mem _ _ hy]
    dsimp only [g]
    rw [map_sub,mul_sub]
  rw [chartPull_of_notMem _ _ hy,chartPull_of_notMem _ _ hy,chartPull_of_notMem _ _ hy,sub_zero]

end FourDimensions.Internal
end
end
