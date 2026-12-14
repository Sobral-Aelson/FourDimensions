module

public import FourDimensions.Internal.Model.Data
import FourDimensions.Internal.Geometry.Lines

/-! # The model Hessian on phase planes in §4

The straight line through a chart lift gives two affine complex coordinates.
We compute the second derivatives of the two real products in the model
and use the line formula for the actual Fréchet Hessian.
-/

public section
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ComplexConjugate

namespace FourDimensions.Internal

/-- The full model is smooth where the first complex coordinate is nonzero. -/
theorem model_smooth (A l : ℝ) (x : Rn 4) (hx : xi x ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (modelFn A l) x := by
  have pr (i : Fin 4) : ContDiff ℝ n (fun y : Rn 4 => y i) :=
    contDiff_euclidean.mp (contDiff_id (E := Rn 4)) i
  have pc (i : Fin 4) : ContDiff ℝ n (fun y : Rn 4 => (y i : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (pr i)
  have hξ : ContDiff ℝ n xi := by
    unfold xi
    simp only [Complex.mk_eq_add_mul_I]
    exact (pc 0).add ((pc 1).mul contDiff_const)
  have hη : ContDiff ℝ n eta := by
    unfold eta
    simp only [Complex.mk_eq_add_mul_I]
    exact (pc 2).add ((pc 3).mul contDiff_const)
  have hB : ContDiff ℝ n B := by
    unfold B
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, xi, eta]
    fun_prop
  have hq : ContDiffAt ℝ n (fun y => eta y / xi y) x := by
    simp_rw [div_eq_mul_inv]
    exact hη.contDiffAt.mul (hξ.contDiffAt.inv hx)
  have hR : ContDiffAt ℝ n (fun y => (beta l * (eta y / xi y)).re) x :=
    Complex.reCLM.contDiff.contDiffAt.comp x (contDiffAt_const.mul hq)
  have hL := (hξ.contDiffAt.norm ℝ hx).log (norm_ne_zero_iff.mpr hx)
  exact ((hη.norm_sq ℝ).contDiffAt.mul hR).add ((contDiffAt_const.mul hB.contDiffAt).mul hL)

/-- Value, first derivative and second derivative at zero with a local derivative formula. -/
private def variation (f : ℝ → ℝ) (a b c : ℝ) : Prop :=
  f 0 = a ∧ ∃ d : ℝ → ℝ, d 0 = b ∧ (∀ᶠ u in 𝓝 0, HasDerivAt f (d u) u) ∧
    HasDerivAt d c 0

private lemma variation.second {f : ℝ → ℝ} {a b c : ℝ} (hf : variation f a b c) :
    deriv (deriv f) 0 = c := by
  obtain ⟨_, d, _, hd, hd'⟩ := hf
  have h : deriv f =ᶠ[𝓝 0] d := hd.mono fun _ hu => hu.deriv
  exact h.deriv_eq.trans hd'.deriv

private lemma variation.add {f g : ℝ → ℝ} {a b c x y z : ℝ} (hf : variation f a b c)
    (hg : variation g x y z) : variation (fun u => f u + g u) (a + x) (b + y) (c + z) := by
  obtain ⟨rfl, df, rfl, hdf, hdf'⟩ := hf
  obtain ⟨rfl, dg, rfl, hdg, hdg'⟩ := hg
  refine ⟨rfl, fun u => df u + dg u, rfl, ?_, hdf'.add hdg'⟩
  filter_upwards [hdf, hdg] with u hu hv
  exact hu.add hv

private lemma variation.mul {f g : ℝ → ℝ} {a b c x y z : ℝ} (hf : variation f a b c)
    (hg : variation g x y z) :
    variation (fun u => f u * g u) (a * x) (b * x + a * y)
      (c * x + 2 * b * y + a * z) := by
  obtain ⟨rfl, df, rfl, hdf, hdf'⟩ := hf
  obtain ⟨rfl, dg, rfl, hdg, hdg'⟩ := hg
  refine ⟨rfl, fun u => df u * g u + f u * dg u, rfl, ?_, ?_⟩
  · filter_upwards [hdf, hdg] with u hu hv
    exact hu.mul hv
  · have h := (hdf'.mul hdg.self_of_nhds).add (hdf.self_of_nhds.mul hdg')
    convert h using 1
    ring

private lemma variation.const_mul {f : ℝ → ℝ} {a b c : ℝ} (hf : variation f a b c)
    (k : ℝ) : variation (fun u => k * f u) (k * a) (k * b) (k * c) := by
  obtain ⟨rfl, df, rfl, hdf, hdf'⟩ := hf
  exact ⟨rfl, fun u => k * df u, rfl, hdf.mono fun _ hu => hu.const_mul k, hdf'.const_mul k⟩

private lemma variation_quad (a b c : ℝ) :
    variation (fun u => a + b * u + c * u ^ 2) a b (2 * c) := by
  refine ⟨by simp, fun u => b + 2 * c * u, by simp, ?_, ?_⟩
  · filter_upwards with u
    have h := hasDerivAt_id' u
    convert ((h.const_mul b).const_add a).add ((h.fun_pow 2).const_mul c) using 1
    norm_num
    ring
  · simpa only [mul_one] using (((hasDerivAt_id' (0 : ℝ)).const_mul (2 * c)).const_add b)

private lemma variation_norm (a c : ℂ) :
    variation (fun u : ℝ => ‖a + u * c‖ ^ 2)
      (‖a‖ ^ 2) (2 * (conj a * c).re) (2 * ‖c‖ ^ 2) := by
  have eq : (fun u : ℝ => ‖a + u * c‖ ^ 2) =
      fun u => ‖a‖ ^ 2 + 2 * (conj a * c).re * u + ‖c‖ ^ 2 * u ^ 2 := by
    funext u
    simp [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [eq]
  exact variation_quad _ _ _

private lemma variation_im (a b c : ℂ) :
    variation (fun u : ℝ => (conj (1 + u * b) * (a + u * c)).im)
      a.im (c + conj b * a).im (2 * (conj b * c).im) := by
  have eq : (fun u : ℝ => (conj (1 + u * b) * (a + u * c)).im) =
      fun u => a.im + (c + conj b * a).im * u + (conj b * c).im * u ^ 2 := by
    funext u
    simp
    ring
  rw [eq]
  exact variation_quad _ _ _

private lemma variation_log (b : ℂ) :
    variation (fun u : ℝ => Real.log ‖1 + u * b‖) 0 b.re (-(b ^ 2).re) := by
  let f := fun u : ℝ => ‖1 + u * b‖ ^ 2
  have hv : variation f 1 (2 * b.re) (2 * ‖b‖ ^ 2) := by
    simpa [f] using variation_norm 1 b
  obtain ⟨hf, df, hd, hd₁, hd₂⟩ := hv
  have h₀ : f 0 ≠ 0 := by rw [hf]; norm_num
  have eq : (fun u : ℝ => Real.log ‖1 + u * b‖) = fun u => Real.log (f u) / 2 := by
    funext u
    simp [f, Real.log_pow]
  rw [eq]
  refine ⟨by simp [hf], fun u => df u / f u / 2, by simp [hd, hf], ?_, ?_⟩
  · filter_upwards [hd₁, hd₁.self_of_nhds.continuousAt.eventually_ne h₀] with u hu hne
    exact (hu.log hne).div_const 2
  · have h := (hd₂.div hd₁.self_of_nhds h₀).div_const 2
    convert h using 1
    rw [hf, hd, Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
    ring

private lemma affine_deriv (a c : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => a + u * c) c t := by
  simpa only [Complex.ofReal_one, one_mul] using
    (((hasDerivAt_id' t).ofReal_comp.mul_const c).const_add a)

private lemma variation_ratio (k a b c : ℂ) :
    variation (fun u : ℝ => (k * ((a + u * c) / (1 + u * b))).re)
      (k * a).re (k * (c - a * b)).re (2 * k * b * (a * b - c)).re := by
  let den := fun u : ℝ => 1 + u * b
  have h₀ : den 0 ≠ 0 := by simp [den]
  have hd (u : ℝ) : HasDerivAt den b u := affine_deriv 1 b u
  refine ⟨by simp, fun u => (k * ((c - a * b) / den u ^ 2)).re, by simp [den], ?_, ?_⟩
  · filter_upwards [(hd 0).continuousAt.eventually_ne h₀] with u hu
    have h := (((affine_deriv a c u).div (hd u) hu).const_mul k)
    have e : c * den u - (a + (u : ℂ) * c) * b = c - a * b := by
      unfold den
      ring
    rw [e] at h
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt u h
  · have h := (((hasDerivAt_const (0 : ℝ) (c - a * b)).div ((hd 0).fun_pow 2)
      (pow_ne_zero _ h₀)).const_mul k)
    have e : HasDerivAt (fun u => k * ((c - a * b) / den u ^ 2))
        (2 * k * b * (a * b - c)) (0 : ℝ) := by
      convert h using 1
      norm_num [den]
      ring
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 e

private def slice (A : ℝ) (k a b c : ℂ) (u : ℝ) : ℝ :=
  ‖a + u * c‖ ^ 2 * (k * ((a + u * c) / (1 + u * b))).re +
    A * (2 * (conj (1 + u * b) * (a + u * c)).im) * Real.log ‖1 + u * b‖

private lemma slice_second (A : ℝ) (k a b c : ℂ) :
    deriv (deriv (slice A k a b c)) 0 =
      2 * ‖c‖ ^ 2 * (k * a).re + 4 * (conj a * c).re * (k * (c - a * b)).re +
      ‖a‖ ^ 2 * (2 * k * b * (a * b - c)).re +
      A * (4 * (c + conj b * a).im * b.re - 2 * a.im * (b ^ 2).re) := by
  have h₁ := (variation_norm a c).mul (variation_ratio k a b c)
  have h₂ := (((variation_im a b c).const_mul 2).const_mul A).mul (variation_log b)
  exact (h₁.add h₂).second.trans (by ring)

private lemma model_slice_second (A l : ℝ) (a r : ℂ) (s t : ℝ) :
    deriv (deriv (slice A (beta l) a (r * s) (r * t))) 0 =
      modelQuad A l a r s t := by
  have e₁ : beta l * (r * t - a * (r * s)) = beta l * r * (t - a * s) := by ring
  have e₂ : 2 * beta l * (r * s) * (a * (r * s) - r * t) =
      2 * (beta l * r ^ 2 * s * (a * s - t)) := by ring
  rw [slice_second, e₁, e₂, modelQuad]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    ← mul_assoc (conj a), mul_pow r (s : ℂ), ← Complex.ofReal_pow]
  have e₃ (z : ℂ) (u : ℝ) : (z * u).re = z.re * u := by simp
  have e₄ (z : ℂ) : (2 * z).re = 2 * z.re := by simp
  simp only [e₃, e₄, map_mul, Complex.conj_ofReal]
  ring

private lemma model_line (A l : ℝ) (p : ℝ × ℂ) (w : ℂ) (s t : ℝ) :
    (fun u : ℝ => modelFn A l (chartLift p + u • planeVec w s t)) =
      slice A (beta l) p.2 (conj (wave p.1) * w * s) (conj (wave p.1) * w * t) := by
  let e := wave p.1
  have he : ‖e‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have ne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)
  have eu : e * conj e = 1 := by rw [Complex.mul_conj', he]; simp
  have eu' : conj e * e = 1 := by rw [mul_comm, eu]
  funext u
  have phase (a : ℂ) (v : ℝ) :
      e * a + u * (w * v) = e * (a + u * (conj e * w * v)) := by
    calc
      _ = e * a + u * ((e * conj e) * w * v) := by rw [eu, one_mul]
      _ = _ := by ring
  have hξ (x y : Rn 4) : xi (x + u • y) = xi x + u * xi y := by
    apply Complex.ext <;> simp [xi]
  have hη (x y : Rn 4) : eta (x + u • y) = eta x + u * eta y := by
    apply Complex.ext <;> simp [eta]
  have hx : xi (chartLift p + u • planeVec w s t) = e * (1 + u * (conj e * w * s)) := by
    rw [hξ]
    change e + u * (w * s) = _
    simpa only [mul_one] using phase 1 s
  have hy : eta (chartLift p + u • planeVec w s t) = e * (p.2 + u * (conj e * w * t)) := by
    rw [hη]
    exact phase p.2 t
  have prod (x y : ℂ) : conj (e * x) * (e * y) = conj x * y := by
    rw [map_mul, mul_mul_mul_comm, eu', one_mul]
  rw [modelFn, B, hx, hy, prod, mul_div_mul_left _ _ ne, norm_mul, norm_mul, he,
    one_mul, one_mul]
  rfl

/-- The model Hessian evaluated on any vector in the chosen phase plane. -/
theorem model_hessian (A l : ℝ) (p : ℝ × ℂ) (w : ℂ) (s t : ℝ) :
    fderiv ℝ (fderiv ℝ (modelFn A l)) (chartLift p) (planeVec w s t) (planeVec w s t) =
      modelQuad A l p.2 (conj (wave p.1) * w) s t := by
  have hx : xi (chartLift p) ≠ 0 := Complex.exp_ne_zero _
  rw [hessian_on_line _ _ _ (model_smooth A l _ hx), model_line]
  exact model_slice_second _ _ _ _ _ _

end FourDimensions.Internal
end
end
