module

public import FourDimensions.Internal.Estimate.Family
public import FourDimensions.Internal.Estimate.Transport
public import FourDimensions.Internal.Operator.Matrix
public import FourDimensions.Statements.ProjectiveDist

/-! # Reduction of Proposition 3.1 to a sequence of failing pairs

On the compact unit slice of the cone, a maximum of the quadratic form
is attained. A failure of the bound therefore gives a strict inequality
for every unit test. Evenness permits choosing the shorter chord, and
homogeneity extends the bound to all cone directions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace FourDimensions.Internal

/-- The Proposition 3.1 clause of the shared threshold at fixed a and c. -/
def HessianEstimate (a : Param) (c : ℝ) : Prop :=
  ∀ x y : Sphere, ∃ M N : Sym,
    has_hessian (logProfile a) x.val M ∧ has_hessian (logProfile a) y.val N ∧
    ∃ m : ℝ, IsGreatest {r : ℝ | ∃ v ∈ cone, ‖v‖ = 1 ∧ form (M - N) v v = r} m ∧
      c * a.val ^ (3 / 2 : ℝ) * projectiveDist x y ≤ m

/-- The indefinite quadratic form is homogeneous of degree two. -/
theorem B_smul (c : ℝ) (v : Rn 4) : B (c • v) = c ^ 2 * B v := by
  have h := diagH_smul_test B 0 v c
  rw [diagH_B, diagH_B] at h
  linarith only [h]

/-- All real dilations preserve the null cone. -/
theorem cone_smul (c : ℝ) (v : Rn 4) (hv : v ∈ cone) : c • v ∈ cone := by
  change B v = 0 at hv
  change B (c • v) = 0
  rw [B_smul, hv, mul_zero]

/-- The unit slice contains the first real coordinate direction. -/
theorem cone_unit_nonempty : ∃ v ∈ cone, ‖v‖ = 1 := by
  refine ⟨coords 1 0, ?_, ?_⟩
  · change 2 * (star (1 : ℂ) * 0).im = 0
    simp
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← pair_norm_sq]
    change ‖(1 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 ^ 2
    simp

/-- The set of null directions is closed. -/
theorem cone_closed : IsClosed cone :=
  isClosed_eq (cross_terms_smooth (n := 0)).1.continuous continuous_const

/-- Continuity of a matrix quadratic form in the test vector. -/
theorem continuous_form_diag (M : Sym) : Continuous (fun v => form M v v) := by
  have h (i : Fin 4) : Continuous (fun v : Rn 4 => v i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i
  unfold form
  exact continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => ((h i).mul continuous_const).mul (h j)

/-- The directional maximum exists for any closed set meeting the unit sphere. -/
theorem closed_form_max (M : Sym) {S : Set (Rn 4)} (hs : IsClosed S)
    (hn : ∃ v ∈ S, ‖v‖ = 1) :
    ∃ m : ℝ, IsGreatest {r : ℝ | ∃ v ∈ S, ‖v‖ = 1 ∧ form M v v = r} m := by
  have hc := (isCompact_sphere (0 : Rn 4) 1).inter_right hs
  have he : (Metric.sphere (0 : Rn 4) 1 ∩ S).Nonempty := by
    obtain ⟨v, hv, h⟩ := hn
    exact ⟨v, by simpa [Metric.mem_sphere] using h, hv⟩
  obtain ⟨v, ⟨hv, hv'⟩, hm⟩ := hc.exists_isMaxOn he (continuous_form_diag M).continuousOn
  refine ⟨form M v v, ⟨v, hv', by simpa [Metric.mem_sphere] using hv, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, hw', rfl⟩
  exact hm ⟨by simpa [Metric.mem_sphere] using hw', hw⟩

/-- The maximum over unit null directions is attained. -/
theorem cone_form_max (M : Sym) :
    ∃ m : ℝ, IsGreatest {r : ℝ | ∃ v ∈ cone, ‖v‖ = 1 ∧ form M v v = r} m :=
  closed_form_max M cone_closed cone_unit_nonempty

/-- The unrestricted maximum over unit directions is attained. -/
theorem unit_form_max (M : Sym) :
    ∃ m : ℝ, IsGreatest {r : ℝ | ∃ v : Rn 4, ‖v‖ = 1 ∧ form M v v = r} m := by
  obtain ⟨v, _, hv⟩ := cone_unit_nonempty
  simpa using closed_form_max M isClosed_univ ⟨v, mem_univ _, hv⟩

/-- The second derivative convention evaluates a matrix difference on the diagonal. -/
theorem diagH_sub_form {f g : Rn 4 → ℝ} {x y : Rn 4} {M N : Sym}
    (hx : has_hessian f x M) (hy : has_hessian g y N) (v : Rn 4) :
    diagH f x v - diagH g y v = form (M - N) v v := by
  rw [diagH, diagH, hx.2.2, hy.2.2, form_sub]

/-- The attained maximum formulation is equivalent to a single witnessing
unit test for each pair. No limiting or approximate choice is required. -/
theorem hessianEstimate_iff (a : Param) (c : ℝ) :
    HessianEstimate a c ↔ ∀ x y : Sphere, ∃ v ∈ cone, ‖v‖ = 1 ∧
      c * a.val ^ (3 / 2 : ℝ) * projectiveDist x y ≤
        diagH (logProfile a) x.val v - diagH (logProfile a) y.val v := by
  constructor
  · intro h x y
    obtain ⟨M, N, hx, hy, m, hm, hle⟩ := h x y
    obtain ⟨v, hv, hv', he⟩ := hm.1
    exact ⟨v, hv, hv', by rwa [diagH_sub_form hx hy, he]⟩
  · intro h x y
    obtain ⟨M, hx⟩ := matrix_of_C2 (logProfile_C2 a x.val (unitPoint x).property)
    obtain ⟨N, hy⟩ := matrix_of_C2 (logProfile_C2 a y.val (unitPoint y).property)
    obtain ⟨m, hm⟩ := cone_form_max (M - N)
    obtain ⟨v, hv, hv', hle⟩ := h x y
    rw [diagH_sub_form hx hy] at hle
    exact ⟨M, N, hx, hy, m, hm, hle.trans (hm.2 ⟨v, hv, hv', rfl⟩)⟩

/-- A unit cone bound extends to every cone vector by quadratic homogeneity. -/
theorem diagH_cone_upper {f g : Rn 4 → ℝ} {x y : Rn 4} {m : ℝ}
    (h : ∀ v ∈ cone, ‖v‖ = 1 → diagH f x v - diagH g y v ≤ m) :
    ∀ v ∈ cone, diagH f x v - diagH g y v ≤ m * ‖v‖ ^ 2 := by
  intro v hv
  by_cases hz : v = 0
  · simp [hz, diagH]
  have hn := norm_pos_iff.mpr hz
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    rw [show w = ‖v‖⁻¹ • v from rfl, norm_smul_of_nonneg (inv_pos.mpr hn).le,
      inv_mul_cancel₀ hn.ne']
  have he : ‖v‖ • w = v := smul_inv_smul₀ hn.ne' _
  have hu := mul_le_mul_of_nonneg_left (h w (cone_smul _ _ hv) hw) (sq_nonneg ‖v‖)
  rwa [mul_sub, ← diagH_smul_test, ← diagH_smul_test, he, mul_comm _ m] at hu

/-- The second representative may be chosen to realize the shorter chord. -/
theorem orient_pair (x y : Sphere) :
    ∃ z : Sphere, projectiveDist x z = projectiveDist x y ∧
      ‖x.val - z.val‖ ≤ ‖x.val + z.val‖ ∧ (z.val = y.val ∨ z.val = -y.val) := by
  rcases le_total ‖x.val - y.val‖ ‖x.val + y.val‖ with h | h
  · exact ⟨y, rfl, h, Or.inl rfl⟩
  · refine ⟨⟨-y.val, (norm_neg _).trans y.property⟩, ?_, ?_, Or.inr rfl⟩
    · simp [projectiveDist, sub_eq_add_neg, min_comm]
    · simpa [sub_eq_add_neg] using h

private lemma failure_pair (a : Param) (c : ℝ) (h : ¬ HessianEstimate a c) :
    ∃ x y : Sphere, 0 < projectiveDist x y ∧ ‖x.val - y.val‖ ≤ ‖x.val + y.val‖ ∧
      ∀ v ∈ cone, diagH (logProfile a) x.val v - diagH (logProfile a) y.val v ≤
        c * a.val ^ (3 / 2 : ℝ) * projectiveDist x y * ‖v‖ ^ 2 := by
  rw [hessianEstimate_iff] at h
  obtain ⟨x, h⟩ := not_forall.mp h
  obtain ⟨y, h⟩ := not_forall.mp h
  obtain ⟨z, he, hd, hz⟩ := orient_pair x y
  have hl (v : Rn 4) (hv : v ∈ cone) (hv' : ‖v‖ = 1) :
      diagH (logProfile a) x.val v - diagH (logProfile a) z.val v <
        c * a.val ^ (3 / 2 : ℝ) * projectiveDist x z := by
    rw [he]
    have h' : diagH (logProfile a) z.val v = diagH (logProfile a) y.val v := by
      rcases hz with hzy | hzy
      · rw [hzy]
      · rw [hzy, diagH_neg a y.val v (unitPoint y).property]
    rw [h']
    exact lt_of_not_ge fun hh => h ⟨v, hv, hv', hh⟩
  refine ⟨x, z, ?_, hd, diagH_cone_upper (fun v hv hv' => (hl v hv hv').le)⟩
  rw [projectiveDist, min_eq_left hd, norm_pos_iff, sub_ne_zero]
  intro hxz
  obtain ⟨v, hv, hv'⟩ := cone_unit_nonempty
  have h' := hl v hv hv'
  rw [projectiveDist, min_eq_left hd, hxz, sub_self, sub_self, norm_zero, mul_zero] at h'
  exact lt_irrefl _ h'

/-- If the uniform estimate fails, there is a sequence of oriented,
projectively distinct pairs with vanishing error and parameter. -/
theorem estimate_failure
    (h : ¬ ∃ a₀ : Param, ∃ c : ℝ, 0 < c ∧ ∀ a : Param, a.val < a₀.val → HessianEstimate a c) :
    ∃ (a : ℕ → Param) (ε : ℕ → ℝ) (x y : ℕ → Sphere),
      Tendsto (fun i => (a i).val) atTop (𝓝 0) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ i, 0 < ε i ∧ 0 < projectiveDist (x i) (y i) ∧
        ‖(x i).val - (y i).val‖ ≤ ‖(x i).val + (y i).val‖ ∧
        ∀ v ∈ cone, diagH (logProfile (a i)) (x i).val v - diagH (logProfile (a i)) (y i).val v ≤
          ε i * (a i).val ^ (3 / 2 : ℝ) * projectiveDist (x i) (y i) * ‖v‖ ^ 2 := by
  obtain ⟨ε, _, he, ht⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ) < 1)
  have hf (i : ℕ) : ∃ a : Param, a.val < ε i ∧ ¬ HessianEstimate a (ε i) := by
    by_contra! hh
    exact h ⟨⟨ε i, he i⟩, ε i, (he i).1, hh⟩
  choose a ha hf using hf
  choose x y hxy using fun i => failure_pair (a i) (ε i) (hf i)
  refine ⟨a, ε, x, y, ?_, ht, fun i => ⟨(he i).1, hxy i⟩⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun i => (a i).property.1.le) (fun i => (ha i).le)

end FourDimensions.Internal
end
end
