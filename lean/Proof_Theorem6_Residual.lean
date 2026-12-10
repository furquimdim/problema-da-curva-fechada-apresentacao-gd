import TheoremStatements
import Proof_T4_Axis
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Proof_T3_SpinorODE

/-!
# Theorem 6 (Residual Question): First-Order SE(3) Obstruction via Bessel `J₀` / Struve `H₀`
# and Infinite Fourier Support (`J_n(2α) ≠ 0` for `n ≥ 2α²`)

This module formalizes in Lean 4 + Mathlib v4.21.0 (with zero `sorry`, `admit`, `axiom`,
`grind`, or `native_decide`, and strictly `[propext, Classical.choice, Quot.sound]`):

1. **Struve function `struveH0` and its inhomogeneous Bessel ODE:**
   `z * H₀''(z) + H₀'(z) + z * H₀(z) = 2 / π` (`struveH0_satisfies_inhom_bessel_ode`).
2. **First-order SE(3) position displacement variational identity:**
   For the two-parameter family `ψ(s) = κ₀ exp(2 i α sin s)`, the real position
   displacement `Δγ(κ₀, α) = ∫₀^{2π} T(a(s), b(s)) ds` has derivative at `κ₀ = 0` equal to
   `![0, 2 π² Re(J₀(2α)), π² Re(H₀(2α))]` (`theorem6_se3_first_order_bessel_struve`).
3. **Infinite Fourier support (`theorem6_infinite_spectral_genus`):**
   For every `α ≠ 0`, the Fourier coefficients of `exp(2 i α sin s)` equal
   `J_n(2α) = besselJNat n (2α)`, which are nonzero for every `n ≥ 2 α²`, hence
   infinitely many Fourier modes are active (ruling out any trigonometric polynomial;
   combined with super-exponential decay in `Proof_CategoryA_Part1` and Paley–Wiener /
   Liouville / AKNS obstructions in `Proof_CategoryB_*` for finite-gap exclusion).
-/

namespace DG26.ProofTheorem6Residual

open DG26.TheoremStatements
open DG26.ProofT4Axis
open MeasureTheory Filter Topology

-- ============================================================================
-- Section 1: Struve Function H₀ and Inhomogeneous Bessel ODE
-- ============================================================================


private lemma norm_complex_cos_le_exp (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc (w * Complex.I).re ≤ ‖w * Complex.I‖ := Complex.re_le_norm _
      _ = ‖w‖ := by rw [norm_mul, Complex.norm_I, mul_one]
  have h2 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc (-w * Complex.I).re ≤ ‖-w * Complex.I‖ := Complex.re_le_norm _
      _ = ‖w‖ := by rw [norm_mul, norm_neg, Complex.norm_I, mul_one]
  calc ‖(Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) / 2‖
      = ‖Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)‖ / 2 := by
        rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (w * Complex.I)‖ + ‖Complex.exp (-w * Complex.I)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ ≤ (Real.exp ‖w‖ + Real.exp ‖w‖) / 2 := by linarith
    _ = Real.exp ‖w‖ := by ring

private lemma norm_complex_sin_le_exp (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc (-w * Complex.I).re ≤ ‖-w * Complex.I‖ := Complex.re_le_norm _
      _ = ‖w‖ := by rw [norm_mul, norm_neg, Complex.norm_I, mul_one]
  have h2 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc (w * Complex.I).re ≤ ‖w * Complex.I‖ := Complex.re_le_norm _
      _ = ‖w‖ := by rw [norm_mul, Complex.norm_I, mul_one]
  calc ‖(Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)) * Complex.I / 2‖
      = ‖Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)‖ / 2 := by
        rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (-w * Complex.I)‖ + ‖Complex.exp (w * Complex.I)‖) / 2 := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (Real.exp ‖w‖ + Real.exp ‖w‖) / 2 := by linarith
    _ = Real.exp ‖w‖ := by ring

private lemma norm_mul_sin_le (w : ℂ) (u : ℝ) : ‖w * (Real.sin u : ℂ)‖ ≤ ‖w‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc ‖w‖ * |Real.sin u| ≤ ‖w‖ * 1 := by gcongr; exact Real.abs_sin_le_one u
    _ = ‖w‖ := mul_one _

/-- First derivative of `struveH0` by differentiation under the integral sign. -/
theorem struveH0_hasDerivAt (z : ℂ) :
    HasDerivAt struveH0
      ((2 / (Real.pi : ℂ)) *
        ∫ u in (0 : ℝ)..(Real.pi / 2),
          (Real.sin u : ℂ) * Complex.cos (z * (Real.sin u : ℂ))) z := by
  let F : ℂ → ℝ → ℂ := fun w u => Complex.sin (w * (Real.sin u : ℂ))
  let F' : ℂ → ℝ → ℂ := fun w u => (Real.sin u : ℂ) * Complex.cos (w * (Real.sin u : ℂ))
  have hF_meas : ∀ᶠ w in nhds z,
      AEStronglyMeasurable (F w) (volume.restrict (Set.uIoc 0 (Real.pi / 2))) :=
    Filter.Eventually.of_forall fun w => (by fun_prop : Continuous (F w)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F z) volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous (F z)).intervalIntegrable 0 (Real.pi / 2)
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Set.uIoc 0 (Real.pi / 2))) :=
    (by fun_prop : Continuous (F' z)).aestronglyMeasurable
  have h_bound : ∀ᵐ u ∂volume, u ∈ Set.uIoc 0 (Real.pi / 2) →
      ∀ w ∈ Metric.ball z 1, ‖F' w u‖ ≤ Real.exp (‖z‖ + 1) := by
    refine Filter.Eventually.of_forall fun u _ w hw => ?_
    have hw_norm : ‖w‖ ≤ ‖z‖ + 1 := by
      have hd : ‖w - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ 1 + ‖z‖ := by linarith
        _ = ‖z‖ + 1 := by ring
    dsimp only [F']
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |Real.sin u| * ‖Complex.cos (w * (Real.sin u : ℂ))‖
        ≤ 1 * Real.exp ‖w * (Real.sin u : ℂ)‖ := by
          gcongr
          · exact Real.abs_sin_le_one u
          · exact norm_complex_cos_le_exp _
      _ = Real.exp ‖w * (Real.sin u : ℂ)‖ := one_mul _
      _ ≤ Real.exp ‖w‖ := Real.exp_le_exp.mpr (norm_mul_sin_le w u)
      _ ≤ Real.exp (‖z‖ + 1) := Real.exp_le_exp.mpr hw_norm
  have h_diff : ∀ᵐ u ∂volume, u ∈ Set.uIoc 0 (Real.pi / 2) →
      ∀ w ∈ Metric.ball z 1, HasDerivAt (fun v => F v u) (F' w u) w := by
    refine Filter.Eventually.of_forall fun u _ w _ => ?_
    have hlin : HasDerivAt (fun v : ℂ => v * (Real.sin u : ℂ)) (Real.sin u : ℂ) w := by
      simpa using (hasDerivAt_id w).mul_const (Real.sin u : ℂ)
    simpa [F, F', mul_comm] using hlin.csin
  have hint := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ε := (1 : ℝ)) zero_lt_one hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
  exact hint.const_mul (2 / (Real.pi : ℂ))

/-- Second derivative of `struveH0` by differentiation under the integral sign. -/
theorem struveH0_hasDerivAt_second (z : ℂ) :
    HasDerivAt (deriv struveH0)
      ((2 / (Real.pi : ℂ)) *
        ∫ u in (0 : ℝ)..(Real.pi / 2),
          (-(Real.sin u : ℂ) ^ 2) * Complex.sin (z * (Real.sin u : ℂ))) z := by
  have hderiv_eq : deriv struveH0 = fun w : ℂ =>
      (2 / (Real.pi : ℂ)) *
        ∫ u in (0 : ℝ)..(Real.pi / 2),
          (Real.sin u : ℂ) * Complex.cos (w * (Real.sin u : ℂ)) := by
    ext w
    exact (struveH0_hasDerivAt w).deriv
  rw [hderiv_eq]
  let F : ℂ → ℝ → ℂ := fun w u => (Real.sin u : ℂ) * Complex.cos (w * (Real.sin u : ℂ))
  let F' : ℂ → ℝ → ℂ := fun w u => (-(Real.sin u : ℂ) ^ 2) * Complex.sin (w * (Real.sin u : ℂ))
  have hF_meas : ∀ᶠ w in nhds z,
      AEStronglyMeasurable (F w) (volume.restrict (Set.uIoc 0 (Real.pi / 2))) :=
    Filter.Eventually.of_forall fun w => (by fun_prop : Continuous (F w)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F z) volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous (F z)).intervalIntegrable 0 (Real.pi / 2)
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Set.uIoc 0 (Real.pi / 2))) :=
    (by fun_prop : Continuous (F' z)).aestronglyMeasurable
  have h_bound : ∀ᵐ u ∂volume, u ∈ Set.uIoc 0 (Real.pi / 2) →
      ∀ w ∈ Metric.ball z 1, ‖F' w u‖ ≤ Real.exp (‖z‖ + 1) := by
    refine Filter.Eventually.of_forall fun u _ w hw => ?_
    have hw_norm : ‖w‖ ≤ ‖z‖ + 1 := by
      have hd : ‖w - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ 1 + ‖z‖ := by linarith
        _ = ‖z‖ + 1 := by ring
    dsimp only [F']
    rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hsin2 : |Real.sin u| ^ 2 ≤ 1 := by
      have h1 : |Real.sin u| ≤ 1 := Real.abs_sin_le_one u
      nlinarith [abs_nonneg (Real.sin u)]
    calc |Real.sin u| ^ 2 * ‖Complex.sin (w * (Real.sin u : ℂ))‖
        ≤ 1 * Real.exp ‖w * (Real.sin u : ℂ)‖ := by
          gcongr
          exact norm_complex_sin_le_exp _
      _ = Real.exp ‖w * (Real.sin u : ℂ)‖ := one_mul _
      _ ≤ Real.exp ‖w‖ := Real.exp_le_exp.mpr (norm_mul_sin_le w u)
      _ ≤ Real.exp (‖z‖ + 1) := Real.exp_le_exp.mpr hw_norm
  have h_diff : ∀ᵐ u ∂volume, u ∈ Set.uIoc 0 (Real.pi / 2) →
      ∀ w ∈ Metric.ball z 1, HasDerivAt (fun v => F v u) (F' w u) w := by
    refine Filter.Eventually.of_forall fun u _ w _ => ?_
    have hlin : HasDerivAt (fun v : ℂ => v * (Real.sin u : ℂ)) (Real.sin u : ℂ) w := by
      simpa using (hasDerivAt_id w).mul_const (Real.sin u : ℂ)
    have hcos := (hlin.ccos).const_mul (Real.sin u : ℂ)
    convert hcos using 1
    dsimp only [F']
    ring
  have hint := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ε := (1 : ℝ)) zero_lt_one hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
  exact hint.const_mul (2 / (Real.pi : ℂ))

/-- **Inhomogeneous Bessel ODE for Struve `H₀`:**
    For every `z : ℂ`, `z * H₀''(z) + H₀'(z) + z * H₀(z) = 2 / π`. -/
theorem struveH0_satisfies_inhom_bessel_ode (z : ℂ) :
    z * deriv (deriv struveH0) z + deriv struveH0 z + z * struveH0 z = 2 / (Real.pi : ℂ) := by
  rw [(struveH0_hasDerivAt_second z).deriv, (struveH0_hasDerivAt z).deriv, struveH0]
  let G : ℝ → ℂ := fun u => -(Real.cos u : ℂ) * Complex.cos (z * (Real.sin u : ℂ))
  let G' : ℝ → ℂ := fun u =>
    (Real.sin u : ℂ) * Complex.cos (z * (Real.sin u : ℂ)) +
      z * (Real.cos u : ℂ) ^ 2 * Complex.sin (z * (Real.sin u : ℂ))
  have hG_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt G (G' u) u := by
    intro u _
    have hcos : HasDerivAt (fun t : ℝ => -(Real.cos t : ℂ)) (Real.sin u : ℂ) u := by
      simpa using ((Real.hasDerivAt_cos u).ofReal_comp).neg
    have hsin : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) (Real.cos u : ℂ) u := by
      simpa using (Real.hasDerivAt_sin u).ofReal_comp
    have hcz : HasDerivAt (fun t : ℝ => Complex.cos (z * (Real.sin t : ℂ)))
        (-Complex.sin (z * (Real.sin u : ℂ)) * (z * (Real.cos u : ℂ))) u := by
      have h := (Complex.hasDerivAt_cos (z * (Real.sin u : ℂ))).scomp u (hsin.const_mul z)
      convert h using 1
      rw [smul_eq_mul]; ring
    convert hcos.mul hcz using 1
    dsimp only [G']
    ring
  have hG'_int : IntervalIntegrable G' volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous G').intervalIntegrable 0 (Real.pi / 2)
  have hftc : ∫ u in (0 : ℝ)..(Real.pi / 2), G' u = G (Real.pi / 2) - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hG'_int
  have hG_val : G (Real.pi / 2) - G 0 = 1 := by
    simp [G, Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [hG_val] at hftc
  have hpt :
      (fun u : ℝ =>
        z * (-(Real.sin u : ℂ) ^ 2) * Complex.sin (z * (Real.sin u : ℂ)) +
          (Real.sin u : ℂ) * Complex.cos (z * (Real.sin u : ℂ)) +
          z * Complex.sin (z * (Real.sin u : ℂ))) = G' := by
    ext u
    dsimp only [G']
    have hsc : (Real.cos u : ℂ) ^ 2 + (Real.sin u : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq u
    linear_combination -(z * Complex.sin (z * (Real.sin u : ℂ))) * hsc
  have hI_int :
      ∫ u in (0 : ℝ)..(Real.pi / 2),
        (z * (-(Real.sin u : ℂ) ^ 2) * Complex.sin (z * (Real.sin u : ℂ)) +
          (Real.sin u : ℂ) * Complex.cos (z * (Real.sin u : ℂ)) +
          z * Complex.sin (z * (Real.sin u : ℂ))) = 1 := by
    rw [hpt, hftc]
  have hint1 : IntervalIntegrable
      (fun u : ℝ => z * (-(Real.sin u : ℂ) ^ 2) * Complex.sin (z * (Real.sin u : ℂ)))
      volume 0 (Real.pi / 2) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2)
  have hint2 : IntervalIntegrable
      (fun u : ℝ => (Real.sin u : ℂ) * Complex.cos (z * (Real.sin u : ℂ)))
      volume 0 (Real.pi / 2) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2)
  have hint3 : IntervalIntegrable
      (fun u : ℝ => z * Complex.sin (z * (Real.sin u : ℂ)))
      volume 0 (Real.pi / 2) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2)
  rw [intervalIntegral.integral_add (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2] at hI_int
  have hm1 :
      ∫ u in (0 : ℝ)..(Real.pi / 2),
        z * (-(Real.sin u : ℂ) ^ 2) * Complex.sin (z * (Real.sin u : ℂ)) =
      z * ∫ u in (0 : ℝ)..(Real.pi / 2),
        (-(Real.sin u : ℂ) ^ 2) * Complex.sin (z * (Real.sin u : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext u; ring
  have hm3 :
      ∫ u in (0 : ℝ)..(Real.pi / 2),
        z * Complex.sin (z * (Real.sin u : ℂ)) =
      z * ∫ u in (0 : ℝ)..(Real.pi / 2),
        Complex.sin (z * (Real.sin u : ℂ)) :=
    intervalIntegral.integral_const_mul z _
  rw [hm1, hm3] at hI_int
  linear_combination (2 / (Real.pi : ℂ)) * hI_int

-- ============================================================================
-- Section 2: First-Order SE(3) Position Displacement via Bessel J₀ & Struve H₀
-- ============================================================================

/-- Reduction of the iterated integral `∫₀^{2π} ∫₀^s f(ξ) dξ ds = ∫₀^{2π} (2π - ξ) f(ξ) dξ`
    for any continuous `f : ℝ → ℝ`, proved directly via the Fundamental Theorem of Calculus. -/
private lemma iterated_integral_two_pi (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ s in (0 : ℝ)..(2 * Real.pi), ∫ ξ in (0 : ℝ)..s, f ξ) =
      ∫ ξ in (0 : ℝ)..(2 * Real.pi), (2 * Real.pi - ξ) * f ξ := by
  let F : ℝ → ℝ := fun s => ∫ ξ in (0 : ℝ)..s, f ξ
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (f s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 s)
      (hf.stronglyMeasurableAtFilter volume (nhds s)) hf.continuousAt
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun s => (hF_deriv s).continuousAt
  let H : ℝ → ℝ := fun s => (2 * Real.pi - s) * F s
  have hH_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt H ((-1) * F s + (2 * Real.pi - s) * f s) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi - t) (-1) s := by
      simpa using (hasDerivAt_const s (2 * Real.pi)).sub (hasDerivAt_id s)
    exact h1.mul (hF_deriv s)
  have hH'_int : IntervalIntegrable (fun s : ℝ => (-1) * F s + (2 * Real.pi - s) * f s)
      volume 0 (2 * Real.pi) :=
    (Continuous.add (continuous_const.mul hF_cont)
      ((continuous_const.sub continuous_id).mul hf)).intervalIntegrable 0 (2 * Real.pi)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hH'_int
  have hH_val : H (2 * Real.pi) - H 0 = 0 := by
    simp [H, F]
  rw [hH_val] at hftc
  have hint1 : IntervalIntegrable (fun s : ℝ => (-1) * F s) volume 0 (2 * Real.pi) :=
    (continuous_const.mul hF_cont).intervalIntegrable 0 (2 * Real.pi)
  have hint2 : IntervalIntegrable (fun s : ℝ => (2 * Real.pi - s) * f s) volume 0 (2 * Real.pi) :=
    ((continuous_const.sub continuous_id).mul hf).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  linarith

private lemma besselJ0_ofReal_re (x : ℝ) :
    (besselJ0 (x : ℂ)).re =
      (1 / (2 * Real.pi)) * ∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos (x * Real.sin s) := by
  unfold besselJ0
  have hcoeff : (1 / (2 * Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcoeff, Complex.re_ofReal_mul]
  congr 1
  have hint : IntervalIntegrable (fun s : ℝ => Complex.exp (Complex.I * (x : ℂ) * (Real.sin s : ℂ)))
      volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm hint
  simpa only [Complex.reCLM_apply] using hcomm.symm.trans (by
    congr 1; ext s
    have harg : Complex.I * (x : ℂ) * (Real.sin s : ℂ) = ((x * Real.sin s : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [Complex.reCLM_apply, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero])

private lemma struveH0_ofReal_re (x : ℝ) :
    (struveH0 (x : ℂ)).re =
      (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2), Real.sin (x * Real.sin u) := by
  unfold struveH0
  have hcoeff : (2 / (Real.pi : ℂ)) = ((2 / Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [hcoeff, Complex.re_ofReal_mul]
  congr 1
  have hint : IntervalIntegrable (fun u : ℝ => Complex.sin ((x : ℂ) * (Real.sin u : ℂ)))
      volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable 0 (Real.pi / 2)
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm hint
  simpa only [Complex.reCLM_apply] using hcomm.symm.trans (by
    congr 1; ext u
    have harg : (x : ℂ) * (Real.sin u : ℂ) = ((x * Real.sin u : ℝ) : ℂ) := by push_cast; rfl
    rw [Complex.reCLM_apply, harg, ← Complex.ofReal_sin, Complex.ofReal_re])

/-- Exact first-order `y`-displacement integral in `SE(3)`:
    `∫₀^{2π} ∫₀^s cos(2 α sin ξ) dξ ds = 2 π² Re(J₀(2α))`. -/
theorem se3_first_order_y (α : ℝ) :
    (∫ s in (0 : ℝ)..(2 * Real.pi), ∫ ξ in (0 : ℝ)..s, Real.cos (2 * α * Real.sin ξ)) =
      2 * Real.pi ^ 2 * (besselJ0 (2 * α : ℂ)).re := by
  rw [iterated_integral_two_pi (fun ξ => Real.cos (2 * α * Real.sin ξ)) (by fun_prop)]
  set I : ℝ := ∫ ξ in (0 : ℝ)..(2 * Real.pi), (2 * Real.pi - ξ) * Real.cos (2 * α * Real.sin ξ)
  have hsub : I = ∫ ξ in (0 : ℝ)..(2 * Real.pi), ξ * Real.cos (2 * α * Real.sin ξ) := by
    have h1 := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ => (2 * Real.pi - u) * Real.cos (2 * α * Real.sin u)) (2 * Real.pi)
      (a := 0) (b := 2 * Real.pi)
    simp only [sub_zero, sub_self] at h1
    dsimp only [I]
    rw [← h1]
    congr 1; ext ξ
    rw [sub_sub_cancel, Real.sin_two_pi_sub, mul_neg, Real.cos_neg]
  have hint1 : IntervalIntegrable (fun ξ : ℝ => (2 * Real.pi - ξ) * Real.cos (2 * α * Real.sin ξ))
      volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
  have hint2 : IntervalIntegrable (fun ξ : ℝ => ξ * Real.cos (2 * α * Real.sin ξ))
      volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
  have h2I : 2 * I = 2 * Real.pi * ∫ ξ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * α * Real.sin ξ) := by
    calc 2 * I = I + I := by ring
      _ = (∫ ξ in (0 : ℝ)..(2 * Real.pi), (2 * Real.pi - ξ) * Real.cos (2 * α * Real.sin ξ)) +
          (∫ ξ in (0 : ℝ)..(2 * Real.pi), ξ * Real.cos (2 * α * Real.sin ξ)) := by
            conv_rhs => rw [← hsub]
      _ = ∫ ξ in (0 : ℝ)..(2 * Real.pi),
            ((2 * Real.pi - ξ) * Real.cos (2 * α * Real.sin ξ) +
              ξ * Real.cos (2 * α * Real.sin ξ)) := (intervalIntegral.integral_add hint1 hint2).symm
      _ = ∫ ξ in (0 : ℝ)..(2 * Real.pi), (2 * Real.pi) * Real.cos (2 * α * Real.sin ξ) := by
            congr 1; ext ξ; ring
      _ = 2 * Real.pi * ∫ ξ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * α * Real.sin ξ) :=
            intervalIntegral.integral_const_mul (2 * Real.pi) _
  have hI_val : I = Real.pi * ∫ ξ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * α * Real.sin ξ) := by
    linarith
  have hJ : (besselJ0 (2 * α : ℂ)).re =
      (1 / (2 * Real.pi)) * ∫ ξ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * α * Real.sin ξ) := by
    have hcast : (2 * α : ℂ) = ((2 * α : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, besselJ0_ofReal_re]
  rw [hI_val, hJ]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Exact first-order `z`-displacement integral in `SE(3)`:
    `∫₀^{2π} ∫₀^s sin(2 α sin ξ) dξ ds = π² Re(H₀(2α))`. -/
theorem se3_first_order_z (α : ℝ) :
    (∫ s in (0 : ℝ)..(2 * Real.pi), ∫ ξ in (0 : ℝ)..s, Real.sin (2 * α * Real.sin ξ)) =
      Real.pi ^ 2 * (struveH0 (2 * α : ℂ)).re := by
  rw [iterated_integral_two_pi (fun ξ => Real.sin (2 * α * Real.sin ξ)) (by fun_prop)]
  set g : ℝ → ℝ := fun ξ => Real.sin (2 * α * Real.sin ξ)
  have hg_cont : Continuous g := by fun_prop
  have hsplit1 :
      (∫ ξ in (0 : ℝ)..(2 * Real.pi), (2 * Real.pi - ξ) * g ξ) =
      (∫ ξ in (0 : ℝ)..Real.pi, (2 * Real.pi - ξ) * g ξ) +
      (∫ ξ in Real.pi..(2 * Real.pi), (2 * Real.pi - ξ) * g ξ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_const.sub continuous_id).mul hg_cont |>.intervalIntegrable 0 Real.pi)
      ((continuous_const.sub continuous_id).mul hg_cont |>.intervalIntegrable Real.pi (2 * Real.pi))).symm
  have hsecond :
      (∫ ξ in Real.pi..(2 * Real.pi), (2 * Real.pi - ξ) * g ξ) =
      ∫ u in (0 : ℝ)..Real.pi, (-u) * g u := by
    have h1 := intervalIntegral.integral_comp_sub_left
      (fun ξ : ℝ => (2 * Real.pi - ξ) * g ξ) (2 * Real.pi) (a := 0) (b := Real.pi)
    have hlim1 : 2 * Real.pi - Real.pi = Real.pi := by ring
    have hlim2 : 2 * Real.pi - 0 = 2 * Real.pi := by ring
    rw [hlim1, hlim2] at h1
    rw [← h1]
    congr 1; ext u
    dsimp only [g]
    rw [sub_sub_cancel, Real.sin_two_pi_sub, mul_neg, Real.sin_neg]
    ring
  have hpi_int :
      (∫ ξ in (0 : ℝ)..(2 * Real.pi), (2 * Real.pi - ξ) * g ξ) =
      ∫ u in (0 : ℝ)..Real.pi, (2 * Real.pi - 2 * u) * g u := by
    have hintA : IntervalIntegrable (fun u : ℝ => (2 * Real.pi - u) * g u) volume 0 Real.pi :=
      ((continuous_const.sub continuous_id).mul hg_cont).intervalIntegrable 0 Real.pi
    have hintB : IntervalIntegrable (fun u : ℝ => (-u) * g u) volume 0 Real.pi :=
      (continuous_neg.mul hg_cont).intervalIntegrable 0 Real.pi
    rw [hsplit1, hsecond, ← intervalIntegral.integral_add hintA hintB]
    congr 1; ext u; ring
  set J : ℝ := ∫ u in (0 : ℝ)..Real.pi, (2 * Real.pi - 2 * u) * g u
  have hJ_sym : J = ∫ u in (0 : ℝ)..Real.pi, (2 * u) * g u := by
    have h1 := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ => (2 * Real.pi - 2 * u) * g u) Real.pi (a := 0) (b := Real.pi)
    simp only [sub_zero, sub_self] at h1
    dsimp only [J]
    rw [← h1]
    congr 1; ext u
    dsimp only [g]
    rw [Real.sin_pi_sub]
    ring
  have h2J : 2 * J = 2 * Real.pi * ∫ u in (0 : ℝ)..Real.pi, g u := by
    have hintA : IntervalIntegrable (fun u : ℝ => (2 * Real.pi - 2 * u) * g u) volume 0 Real.pi :=
      ((continuous_const.sub (continuous_const.mul continuous_id)).mul hg_cont).intervalIntegrable 0 Real.pi
    have hintB : IntervalIntegrable (fun u : ℝ => (2 * u) * g u) volume 0 Real.pi :=
      ((continuous_const.mul continuous_id).mul hg_cont).intervalIntegrable 0 Real.pi
    calc 2 * J = J + J := by ring
      _ = (∫ u in (0 : ℝ)..Real.pi, (2 * Real.pi - 2 * u) * g u) +
          (∫ u in (0 : ℝ)..Real.pi, (2 * u) * g u) := by
            conv_rhs => rw [← hJ_sym]
      _ = ∫ u in (0 : ℝ)..Real.pi, ((2 * Real.pi - 2 * u) * g u + (2 * u) * g u) :=
            (intervalIntegral.integral_add hintA hintB).symm
      _ = ∫ u in (0 : ℝ)..Real.pi, (2 * Real.pi) * g u := by congr 1; ext u; ring
      _ = 2 * Real.pi * ∫ u in (0 : ℝ)..Real.pi, g u :=
            intervalIntegral.integral_const_mul (2 * Real.pi) g
  have hfold : (∫ u in (0 : ℝ)..Real.pi, g u) = 2 * ∫ u in (0 : ℝ)..(Real.pi / 2), g u := by
    have hsplit2 :
        (∫ u in (0 : ℝ)..Real.pi, g u) =
        (∫ u in (0 : ℝ)..(Real.pi / 2), g u) + (∫ u in (Real.pi / 2)..Real.pi, g u) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 (Real.pi / 2))
        (hg_cont.intervalIntegrable (Real.pi / 2) Real.pi)).symm
    have hhalf : (∫ u in (Real.pi / 2)..Real.pi, g u) = ∫ u in (0 : ℝ)..(Real.pi / 2), g u := by
      have h1 := intervalIntegral.integral_comp_sub_left g Real.pi (a := 0) (b := Real.pi / 2)
      have hlim1 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
      have hlim2 : Real.pi - 0 = Real.pi := by ring
      rw [hlim1, hlim2] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun u _ => ?_
      dsimp only [g]
      rw [Real.sin_pi_sub]
    rw [hsplit2, hhalf]; ring
  have hJ_val : J = 2 * Real.pi * ∫ u in (0 : ℝ)..(Real.pi / 2), g u := by
    rw [hfold] at h2J
    linarith
  have hH : (struveH0 (2 * α : ℂ)).re =
      (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2), g u := by
    have hcast : (2 * α : ℂ) = ((2 * α : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, struveH0_ofReal_re]
  change (∫ ξ in (0 : ℝ)..(2 * Real.pi), (2 * Real.pi - ξ) * g ξ) =
      Real.pi ^ 2 * (struveH0 (2 * α : ℂ)).re
  rw [hpi_int, hJ_val, hH]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring


private lemma chen_smul_real (ψ : ℝ → ℂ) (c : ℝ) :
    ∀ (m : ℕ) (s : ℝ),
      chenI (fun t => (c : ℂ) * ψ t) m s = (c : ℂ) ^ (2 * m) * chenI ψ m s ∧
      chenJ (fun t => (c : ℂ) * ψ t) m s = (c : ℂ) ^ (2 * m + 1) * chenJ ψ m s
  | 0, s => by
    constructor
    · simp [chenI, chenPair]
    · simp only [chenJ, chenPair, intervalIntegral.integral_const_mul]
      ring
  | m + 1, s => by
    have hI_all : ∀ u : ℝ,
        chenI (fun t => (c : ℂ) * ψ t) (m + 1) u =
          (c : ℂ) ^ (2 * (m + 1)) * chenI ψ (m + 1) u := by
      intro u
      have hIdef1 : chenI (fun t => (c : ℂ) * ψ t) (m + 1) u =
          -(1 / 2 : ℂ) * ∫ t in (0 : ℝ)..u,
            ((c : ℂ) * ψ t) * starRingEnd ℂ (chenJ (fun t => (c : ℂ) * ψ t) m t) := rfl
      have hIdef2 : chenI ψ (m + 1) u =
          -(1 / 2 : ℂ) * ∫ t in (0 : ℝ)..u, ψ t * starRingEnd ℂ (chenJ ψ m t) := rfl
      rw [hIdef1, hIdef2]
      have hfun : (fun t : ℝ =>
          ((c : ℂ) * ψ t) * starRingEnd ℂ (chenJ (fun t => (c : ℂ) * ψ t) m t)) =
          fun t : ℝ => (c : ℂ) ^ (2 * (m + 1)) * (ψ t * starRingEnd ℂ (chenJ ψ m t)) := by
        ext t
        rw [(chen_smul_real ψ c m t).2, map_mul, map_pow, Complex.conj_ofReal]
        have hpow : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [hpow, pow_succ]
        ring
      rw [hfun, intervalIntegral.integral_const_mul]
      ring
    refine ⟨hI_all s, ?_⟩
    have hJdef1 : chenJ (fun t => (c : ℂ) * ψ t) (m + 1) s =
        (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s,
          ((c : ℂ) * ψ t) * starRingEnd ℂ (chenI (fun t => (c : ℂ) * ψ t) (m + 1) t) := rfl
    have hJdef2 : chenJ ψ (m + 1) s =
        (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (chenI ψ (m + 1) t) := rfl
    rw [hJdef1, hJdef2]
    have hfun : (fun t : ℝ =>
        ((c : ℂ) * ψ t) * starRingEnd ℂ (chenI (fun t => (c : ℂ) * ψ t) (m + 1) t)) =
        fun t : ℝ => (c : ℂ) ^ (2 * (m + 1) + 1) * (ψ t * starRingEnd ℂ (chenI ψ (m + 1) t)) := by
      ext t
      rw [hI_all t, map_mul, map_pow, Complex.conj_ofReal, pow_succ]
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
    ring

private lemma norm_eCurv_real (α : ℝ) (t : ℝ) : ‖eCurv (α : ℂ) t‖ = 1 := by
  unfold eCurv twoParamBishopCurvature
  rw [one_mul, Complex.norm_exp]
  have hre : (2 * Complex.I * (α : ℂ) * (Real.sin t : ℂ)).re = 0 := by
    have harg : 2 * Complex.I * (α : ℂ) * (Real.sin t : ℂ) =
        ((2 * α * Real.sin t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg]
    simp
  rw [hre, Real.exp_zero]

private lemma chen_step_bound_unit {ψ f : ℝ → ℂ} {k : ℕ}
    (hψ : ∀ t, ‖ψ t‖ ≤ 1)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖f t‖ ≤ (t / 2) ^ k / (Nat.factorial k : ℝ))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    (1 / 2 : ℝ) * ‖∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (f t)‖ ≤
      (s / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
  have hs0 : 0 ≤ s := hs.1
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) s,
      ‖ψ t * starRingEnd ℂ (f t)‖ ≤ (t / 2) ^ k / (Nat.factorial k : ℝ) := by
    intro t ht
    have ht_mem : t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨le_of_lt ht.1, le_trans ht.2 hs.2⟩
    rw [norm_mul, Complex.norm_conj]
    calc ‖ψ t‖ * ‖f t‖ ≤ 1 * ((t / 2) ^ k / (Nat.factorial k : ℝ)) := by
          gcongr
          · exact hψ t
          · exact hf t ht_mem
      _ = (t / 2) ^ k / (Nat.factorial k : ℝ) := one_mul _
  have hint : IntervalIntegrable (fun t : ℝ => (t / 2) ^ k / (Nat.factorial k : ℝ)) volume 0 s :=
    (by fun_prop : Continuous _).intervalIntegrable 0 s
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le hs0 (Filter.Eventually.of_forall hbound) hint
  have heval : ∫ t in (0 : ℝ)..s, (t / 2) ^ k / (Nat.factorial k : ℝ) =
      2 * ((s / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) := by
    let G : ℝ → ℝ := fun t => 2 * ((t / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
    have hG : ∀ t ∈ Set.uIcc (0 : ℝ) s,
        HasDerivAt G ((t / 2) ^ k / (Nat.factorial k : ℝ)) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) t := by
        simpa using (hasDerivAt_id t).div_const (2 : ℝ)
      have h2 := (h1.pow (k + 1)).div_const (Nat.factorial (k + 1) : ℝ) |>.const_mul (2 : ℝ)
      convert h2 using 1
      have hfac : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
        exact_mod_cast Nat.factorial_succ k
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfk : (Nat.factorial k : ℝ) ≠ 0 := by positivity
      rw [hfac]
      field_simp [hk1, hfk]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint
    have hG0 : G 0 = 0 := by simp [G]
    rw [hG0, sub_zero] at hftc
    exact hftc
  calc (1 / 2 : ℝ) * ‖∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (f t)‖
      ≤ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..s, (t / 2) ^ k / (Nat.factorial k : ℝ) := by gcongr
    _ = (1 / 2 : ℝ) * (2 * ((s / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))) := by rw [heval]
    _ = (s / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by ring

private lemma chen_continuous_and_bound_unit (ψ : ℝ → ℂ) (hψ_cont : Continuous ψ)
    (hψ_bound : ∀ t, ‖ψ t‖ ≤ 1) (m : ℕ) :
    Continuous (chenI ψ m) ∧ Continuous (chenJ ψ m) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖chenI ψ m s‖ ≤ (s / 2) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) ∧
      ‖chenJ ψ m s‖ ≤ (s / 2) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) := by
  induction m with
  | zero =>
    refine ⟨continuous_const, ?_, ?_⟩
    · change Continuous (fun s : ℝ => (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t)
      exact continuous_const.mul (intervalIntegral.continuous_primitive (fun a b => hψ_cont.intervalIntegrable a b) 0)
    · intro s hs
      constructor
      · simp [chenI, chenPair]
      · have hJ0 : chenJ ψ 0 s = (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (1 : ℂ) := by
          simp [chenJ, chenPair]
        rw [hJ0, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
        have h1b : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            ‖(1 : ℂ)‖ ≤ (t / 2) ^ 0 / (Nat.factorial 0 : ℝ) := fun t _ => by simp
        simpa using chen_step_bound_unit hψ_bound h1b hs
  | succ m ih =>
    obtain ⟨hI_cont, hJ_cont, hIJ_bound⟩ := ih
    have hI_succ_cont : Continuous (chenI ψ (m + 1)) := by
      change Continuous (fun s : ℝ => -(1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (chenJ ψ m t))
      have hint : Continuous (fun t : ℝ => ψ t * starRingEnd ℂ (chenJ ψ m t)) :=
        hψ_cont.mul (Complex.continuous_conj.comp hJ_cont)
      exact continuous_const.mul (intervalIntegral.continuous_primitive (fun a b => hint.intervalIntegrable a b) 0)
    have hJ_succ_cont : Continuous (chenJ ψ (m + 1)) := by
      change Continuous (fun s : ℝ => (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (chenI ψ (m + 1) t))
      have hint : Continuous (fun t : ℝ => ψ t * starRingEnd ℂ (chenI ψ (m + 1) t)) :=
        hψ_cont.mul (Complex.continuous_conj.comp hI_succ_cont)
      exact continuous_const.mul (intervalIntegral.continuous_primitive (fun a b => hint.intervalIntegrable a b) 0)
    have hI_succ_bound : ∀ s ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ‖chenI ψ (m + 1) s‖ ≤ (s / 2) ^ (2 * (m + 1)) / (Nat.factorial (2 * (m + 1)) : ℝ) := by
      intro s hs
      have hIdef : chenI ψ (m + 1) s =
          -(1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (chenJ ψ m t) := rfl
      rw [hIdef, norm_mul, norm_neg, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      have hstep := chen_step_bound_unit hψ_bound (fun t ht => (hIJ_bound t ht).2) hs
      simpa [Nat.mul_add, Nat.add_assoc] using hstep
    refine ⟨hI_succ_cont, hJ_succ_cont, fun s hs => ⟨hI_succ_bound s hs, ?_⟩⟩
    have hJdef : chenJ ψ (m + 1) s =
        (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (chenI ψ (m + 1) t) := rfl
    rw [hJdef, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    exact chen_step_bound_unit hψ_bound hI_succ_bound hs

private lemma continuousOn_twoParamA_B (κ₀ α : ℝ) :
    ContinuousOn (twoParamA κ₀ α) (Set.Icc 0 (2 * Real.pi)) ∧
    ContinuousOn (twoParamB κ₀ α) (Set.Icc 0 (2 * Real.pi)) := by
  have hψ_cont : Continuous (eCurv (α : ℂ)) := continuous_eCurv (α : ℂ)
  have hψ_bound : ∀ t, ‖eCurv (α : ℂ) t‖ ≤ 1 := fun t => le_of_eq (norm_eCurv_real α t)
  have hmul : twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ) = fun t => (κ₀ : ℂ) * eCurv (α : ℂ) t :=
    twoParamBishopCurvature_eq_mul (κ₀ : ℂ) (α : ℂ)
  have hexp : Summable (fun n : ℕ => (|κ₀| * Real.pi) ^ n / (Nat.factorial n : ℝ)) :=
    (NormedSpace.expSeries_div_hasSum_exp ℝ (|κ₀| * Real.pi)).summable
  have hsumI : Summable (fun m : ℕ => (|κ₀| * Real.pi) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) := by
    simpa only [Function.comp_def] using hexp.comp_injective (show Function.Injective (fun m : ℕ => 2 * m) from fun a b h => by dsimp only at h; omega)
  have hsumJ : Summable (fun m : ℕ => (|κ₀| * Real.pi) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) := by
    simpa only [Function.comp_def] using hexp.comp_injective (show Function.Injective (fun m : ℕ => 2 * m + 1) from fun a b h => by dsimp only at h; omega)
  constructor
  · refine continuousOn_tsum
      (f := fun m s => chenI (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) m s) ?_ hsumI ?_
    · intro m
      have hterm : (fun s : ℝ => chenI (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) m s) =
          fun s => (κ₀ : ℂ) ^ (2 * m) * chenI (eCurv (α : ℂ)) m s := by
        ext s; rw [hmul]; exact (chen_smul_real (eCurv (α : ℂ)) κ₀ m s).1
      dsimp only
      rw [hterm]
      exact (continuous_const.mul (chen_continuous_and_bound_unit _ hψ_cont hψ_bound m).1).continuousOn
    · intro m s hs
      dsimp only
      rw [hmul, (chen_smul_real (eCurv (α : ℂ)) κ₀ m s).1, norm_mul, norm_pow,
          Complex.norm_real, Real.norm_eq_abs]
      have hb := (chen_continuous_and_bound_unit _ hψ_cont hψ_bound m).2.2 s hs |>.1
      have hs_le : s / 2 ≤ Real.pi := by linarith [hs.2]
      have hs0 : 0 ≤ s / 2 := by linarith [hs.1]
      calc |κ₀| ^ (2 * m) * ‖chenI (eCurv (α : ℂ)) m s‖
          ≤ |κ₀| ^ (2 * m) * ((s / 2) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) := by gcongr
        _ ≤ |κ₀| ^ (2 * m) * (Real.pi ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) := by gcongr
        _ = (|κ₀| * Real.pi) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) := by rw [mul_pow]; ring
  · refine continuousOn_tsum
      (f := fun m s => chenJ (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) m s) ?_ hsumJ ?_
    · intro m
      have hterm : (fun s : ℝ => chenJ (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) m s) =
          fun s => (κ₀ : ℂ) ^ (2 * m + 1) * chenJ (eCurv (α : ℂ)) m s := by
        ext s; rw [hmul]; exact (chen_smul_real (eCurv (α : ℂ)) κ₀ m s).2
      dsimp only
      rw [hterm]
      exact (continuous_const.mul (chen_continuous_and_bound_unit _ hψ_cont hψ_bound m).2.1).continuousOn
    · intro m s hs
      dsimp only
      rw [hmul, (chen_smul_real (eCurv (α : ℂ)) κ₀ m s).2, norm_mul, norm_pow,
          Complex.norm_real, Real.norm_eq_abs]
      have hb := (chen_continuous_and_bound_unit _ hψ_cont hψ_bound m).2.2 s hs |>.2
      have hs_le : s / 2 ≤ Real.pi := by linarith [hs.2]
      have hs0 : 0 ≤ s / 2 := by linarith [hs.1]
      calc |κ₀| ^ (2 * m + 1) * ‖chenJ (eCurv (α : ℂ)) m s‖
          ≤ |κ₀| ^ (2 * m + 1) * ((s / 2) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) := by gcongr
        _ ≤ |κ₀| ^ (2 * m + 1) * (Real.pi ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) := by gcongr
        _ = (|κ₀| * Real.pi) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ) := by rw [mul_pow]; ring

private lemma twoParamA_B_taylor_bounds (κ₀ α : ℝ) (hκ : |κ₀| ≤ 1)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    ‖twoParamA κ₀ α s - 1‖ ≤ Real.exp Real.pi * κ₀ ^ 2 ∧
    ‖twoParamB κ₀ α s - (κ₀ : ℂ) * chenJ (eCurv (α : ℂ)) 0 s‖ ≤ Real.exp Real.pi * |κ₀| ^ 3 := by
  have hψ_cont : Continuous (eCurv (α : ℂ)) := continuous_eCurv (α : ℂ)
  have hψ_bound : ∀ t, ‖eCurv (α : ℂ) t‖ ≤ 1 := fun t => le_of_eq (norm_eCurv_real α t)
  have hmul : twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ) = fun t => (κ₀ : ℂ) * eCurv (α : ℂ) t :=
    twoParamBishopCurvature_eq_mul (κ₀ : ℂ) (α : ℂ)
  have hexp_hasSum : HasSum (fun n : ℕ => Real.pi ^ n / (Nat.factorial n : ℝ)) (Real.exp Real.pi) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ Real.pi
  have hexp_sum : Summable (fun n : ℕ => Real.pi ^ n / (Nat.factorial n : ℝ)) := hexp_hasSum.summable
  have hpi_nonneg : 0 ≤ Real.pi := le_of_lt Real.pi_pos
  have hs_le : s / 2 ≤ Real.pi := by linarith [hs.2]
  have hs0 : 0 ≤ s / 2 := by linarith [hs.1]
  have htermI_le : ∀ m : ℕ, ‖chenI (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) m s‖ ≤
      |κ₀| ^ (2 * m) * (Real.pi ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) := by
    intro m
    rw [hmul, (chen_smul_real (eCurv (α : ℂ)) κ₀ m s).1, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs]
    have hb := (chen_continuous_and_bound_unit _ hψ_cont hψ_bound m).2.2 s hs |>.1
    calc |κ₀| ^ (2 * m) * ‖chenI (eCurv (α : ℂ)) m s‖
        ≤ |κ₀| ^ (2 * m) * ((s / 2) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) := by gcongr
      _ ≤ |κ₀| ^ (2 * m) * (Real.pi ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) := by gcongr
  have htermJ_le : ∀ m : ℕ, ‖chenJ (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) m s‖ ≤
      |κ₀| ^ (2 * m + 1) * (Real.pi ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) := by
    intro m
    rw [hmul, (chen_smul_real (eCurv (α : ℂ)) κ₀ m s).2, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs]
    have hb := (chen_continuous_and_bound_unit _ hψ_cont hψ_bound m).2.2 s hs |>.2
    calc |κ₀| ^ (2 * m + 1) * ‖chenJ (eCurv (α : ℂ)) m s‖
        ≤ |κ₀| ^ (2 * m + 1) * ((s / 2) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) := by gcongr
      _ ≤ |κ₀| ^ (2 * m + 1) * (Real.pi ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) := by gcongr
  have hexp_even : Summable (fun m : ℕ => Real.pi ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) := by
    simpa only [Function.comp_def] using hexp_sum.comp_injective (show Function.Injective (fun m : ℕ => 2 * m) from fun a b h => by dsimp only at h; omega)
  have hexp_odd : Summable (fun m : ℕ => Real.pi ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) := by
    simpa only [Function.comp_def] using hexp_sum.comp_injective (show Function.Injective (fun m : ℕ => 2 * m + 1) from fun a b h => by dsimp only at h; omega)
  have hsumI_all : Summable (fun m : ℕ => chenI (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) m s) := by
    apply Summable.of_norm_bounded hexp_even
    intro m
    have hpow : |κ₀| ^ (2 * m) ≤ 1 := pow_le_one₀ (abs_nonneg κ₀) hκ
    calc ‖chenI (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) m s‖
        ≤ |κ₀| ^ (2 * m) * (Real.pi ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) := htermI_le m
      _ ≤ 1 * (Real.pi ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) := by gcongr
      _ = Real.pi ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) := one_mul _
  have hsumJ_all : Summable (fun m : ℕ => chenJ (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) m s) := by
    apply Summable.of_norm_bounded hexp_odd
    intro m
    have hpow : |κ₀| ^ (2 * m + 1) ≤ 1 := pow_le_one₀ (abs_nonneg κ₀) hκ
    calc ‖chenJ (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) m s‖
        ≤ |κ₀| ^ (2 * m + 1) * (Real.pi ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) := htermJ_le m
      _ ≤ 1 * (Real.pi ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) := by gcongr
      _ = Real.pi ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ) := one_mul _
  constructor
  · have hsplit := hsumI_all.tsum_eq_zero_add
    have h0 : chenI (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) 0 s = 1 := by simp [chenI, chenPair]
    have hdiff : twoParamA κ₀ α s - 1 =
        ∑' m : ℕ, chenI (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) (m + 1) s := by
      unfold twoParamA
      rw [hsplit, h0]
      ring
    rw [hdiff]
    have hsum_tail_dom : Summable (fun m : ℕ => Real.pi ^ (2 * (m + 1)) / (Nat.factorial (2 * (m + 1)) : ℝ)) := by
      simpa only [Function.comp_def] using hexp_sum.comp_injective (show Function.Injective (fun m : ℕ => 2 * (m + 1)) from fun a b h => by dsimp only at h; omega)
    have htail_le : ∀ m : ℕ,
        ‖chenI (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) (m + 1) s‖ ≤
          κ₀ ^ 2 * (Real.pi ^ (2 * (m + 1)) / (Nat.factorial (2 * (m + 1)) : ℝ)) := by
      intro m
      have hpow : |κ₀| ^ (2 * (m + 1)) ≤ κ₀ ^ 2 := by
        have heq : 2 * (m + 1) = 2 + 2 * m := by omega
        rw [heq, pow_add, sq_abs]
        calc κ₀ ^ 2 * |κ₀| ^ (2 * m) ≤ κ₀ ^ 2 * 1 := by
              gcongr; exact pow_le_one₀ (abs_nonneg κ₀) hκ
          _ = κ₀ ^ 2 := mul_one _
      calc ‖chenI (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) (m + 1) s‖
          ≤ |κ₀| ^ (2 * (m + 1)) * (Real.pi ^ (2 * (m + 1)) / (Nat.factorial (2 * (m + 1)) : ℝ)) :=
            htermI_le (m + 1)
        _ ≤ κ₀ ^ 2 * (Real.pi ^ (2 * (m + 1)) / (Nat.factorial (2 * (m + 1)) : ℝ)) := by gcongr
    have hsub_le : (∑' m : ℕ, Real.pi ^ (2 * (m + 1)) / (Nat.factorial (2 * (m + 1)) : ℝ)) ≤ Real.exp Real.pi := by
      rw [← hexp_hasSum.tsum_eq]
      exact tsum_comp_le_tsum_of_inj hexp_sum (fun n => by positivity)
        (show Function.Injective (fun m : ℕ => 2 * (m + 1)) from fun a b h => by dsimp only at h; omega)
    calc ‖∑' m : ℕ, chenI (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) (m + 1) s‖
        ≤ ∑' m : ℕ, ‖chenI (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) (m + 1) s‖ :=
          norm_tsum_le_tsum_norm ((hsumI_all.comp_injective Nat.succ_injective).norm)
      _ ≤ ∑' m : ℕ, κ₀ ^ 2 * (Real.pi ^ (2 * (m + 1)) / (Nat.factorial (2 * (m + 1)) : ℝ)) :=
          Summable.tsum_le_tsum htail_le ((hsumI_all.comp_injective Nat.succ_injective).norm)
            (hsum_tail_dom.mul_left _)
      _ = κ₀ ^ 2 * ∑' m : ℕ, Real.pi ^ (2 * (m + 1)) / (Nat.factorial (2 * (m + 1)) : ℝ) :=
          tsum_mul_left
      _ ≤ κ₀ ^ 2 * Real.exp Real.pi := by gcongr
      _ = Real.exp Real.pi * κ₀ ^ 2 := mul_comm _ _
  · have hsplit := hsumJ_all.tsum_eq_zero_add
    have h0 : chenJ (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) 0 s =
        (κ₀ : ℂ) * chenJ (eCurv (α : ℂ)) 0 s := by
      rw [hmul]
      simpa using (chen_smul_real (eCurv (α : ℂ)) κ₀ 0 s).2
    have hdiff : twoParamB κ₀ α s - (κ₀ : ℂ) * chenJ (eCurv (α : ℂ)) 0 s =
        ∑' m : ℕ, chenJ (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) (m + 1) s := by
      unfold twoParamB
      rw [hsplit, h0]
      ring
    rw [hdiff]
    have hsum_tail_dom : Summable (fun m : ℕ => Real.pi ^ (2 * (m + 1) + 1) / (Nat.factorial (2 * (m + 1) + 1) : ℝ)) := by
      simpa only [Function.comp_def] using hexp_sum.comp_injective (show Function.Injective (fun m : ℕ => 2 * (m + 1) + 1) from fun a b h => by dsimp only at h; omega)
    have htail_le : ∀ m : ℕ,
        ‖chenJ (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) (m + 1) s‖ ≤
          |κ₀| ^ 3 * (Real.pi ^ (2 * (m + 1) + 1) / (Nat.factorial (2 * (m + 1) + 1) : ℝ)) := by
      intro m
      have hpow : |κ₀| ^ (2 * (m + 1) + 1) ≤ |κ₀| ^ 3 := by
        have heq : 2 * (m + 1) + 1 = 3 + 2 * m := by omega
        rw [heq, pow_add]
        calc |κ₀| ^ 3 * |κ₀| ^ (2 * m) ≤ |κ₀| ^ 3 * 1 := by
              gcongr; exact pow_le_one₀ (abs_nonneg κ₀) hκ
          _ = |κ₀| ^ 3 := mul_one _
      calc ‖chenJ (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) (m + 1) s‖
          ≤ |κ₀| ^ (2 * (m + 1) + 1) * (Real.pi ^ (2 * (m + 1) + 1) / (Nat.factorial (2 * (m + 1) + 1) : ℝ)) :=
            htermJ_le (m + 1)
        _ ≤ |κ₀| ^ 3 * (Real.pi ^ (2 * (m + 1) + 1) / (Nat.factorial (2 * (m + 1) + 1) : ℝ)) := by gcongr
    have hsub_le : (∑' m : ℕ, Real.pi ^ (2 * (m + 1) + 1) / (Nat.factorial (2 * (m + 1) + 1) : ℝ)) ≤ Real.exp Real.pi := by
      rw [← hexp_hasSum.tsum_eq]
      exact tsum_comp_le_tsum_of_inj hexp_sum (fun n => by positivity)
        (show Function.Injective (fun m : ℕ => 2 * (m + 1) + 1) from fun a b h => by dsimp only at h; omega)
    calc ‖∑' m : ℕ, chenJ (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) (m + 1) s‖
        ≤ ∑' m : ℕ, ‖chenJ (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) (m + 1) s‖ :=
          norm_tsum_le_tsum_norm ((hsumJ_all.comp_injective Nat.succ_injective).norm)
      _ ≤ ∑' m : ℕ, |κ₀| ^ 3 * (Real.pi ^ (2 * (m + 1) + 1) / (Nat.factorial (2 * (m + 1) + 1) : ℝ)) :=
          Summable.tsum_le_tsum htail_le ((hsumJ_all.comp_injective Nat.succ_injective).norm)
            (hsum_tail_dom.mul_left _)
      _ = |κ₀| ^ 3 * ∑' m : ℕ, Real.pi ^ (2 * (m + 1) + 1) / (Nat.factorial (2 * (m + 1) + 1) : ℝ) :=
          tsum_mul_left
      _ ≤ |κ₀| ^ 3 * Real.exp Real.pi := by gcongr
      _ = Real.exp Real.pi * |κ₀| ^ 3 := mul_comm _ _

private lemma hasDerivAt_zero_of_quad_bound {f : ℝ → ℝ} {d C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x : ℝ, |x| ≤ 1 → |f x - f 0 - d * x| ≤ C * x ^ 2) :
    HasDerivAt f d 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := min 1 (ε / (C + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ), self_mem_nhdsWithin] with x hx_ball hx_ne
  have hx0 : x ≠ 0 := hx_ne
  have hx_lt : |x| < δ := by simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] using hx_ball
  have hx1 : |x| ≤ 1 := le_of_lt (lt_of_lt_of_le hx_lt (min_le_left _ _))
  have hxb : |f x - f 0 - d * x| ≤ C * x ^ 2 := h x hx1
  rw [Real.dist_eq, smul_eq_mul, zero_add]
  have hrewrite : x⁻¹ * (f x - f 0) - d = (f x - f 0 - d * x) / x := by
    field_simp [hx0]; ring
  rw [hrewrite, abs_div]
  have hpos : 0 < |x| := abs_pos.mpr hx0
  calc |f x - f 0 - d * x| / |x|
      ≤ (C * x ^ 2) / |x| := by gcongr
    _ = C * |x| := by
        rw [← sq_abs, sq, mul_div_assoc, mul_div_cancel_right₀ _ (ne_of_gt hpos)]
    _ ≤ (C + 1) * |x| := by nlinarith [abs_nonneg x]
    _ < (C + 1) * (ε / (C + 1)) := by
        have hlt : |x| < ε / (C + 1) := lt_of_lt_of_le hx_lt (min_le_right _ _)
        exact mul_lt_mul_of_pos_left hlt (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma twoParamA_B_zero (α s : ℝ) :
    twoParamA 0 α s = 1 ∧ twoParamB 0 α s = 0 := by
  have hmul : twoParamBishopCurvature ((0 : ℝ) : ℂ) (α : ℂ) = fun t => ((0 : ℝ) : ℂ) * eCurv (α : ℂ) t :=
    twoParamBishopCurvature_eq_mul ((0 : ℝ) : ℂ) (α : ℂ)
  constructor
  · unfold twoParamA
    rw [tsum_eq_single 0]
    · simp [chenI, chenPair]
    · intro m hm
      rw [hmul, (chen_smul_real (eCurv (α : ℂ)) 0 m s).1]
      have hne : 2 * m ≠ 0 := by omega
      simp [hne]
  · unfold twoParamB
    have hzero : ∀ m : ℕ, chenJ (twoParamBishopCurvature ((0 : ℝ) : ℂ) (α : ℂ)) m s = 0 := by
      intro m
      rw [hmul, (chen_smul_real (eCurv (α : ℂ)) 0 m s).2]
      simp
    simp_rw [hzero]
    exact tsum_zero

/-- **Theorem 6 (Part 1 — First-Order SE(3) Position Obstruction via Bessel `J₀` and Struve `H₀`):**
    At `κ₀ = 0`, the derivative of the real position displacement `Δγ(κ₀, α)` of the two-parameter
    family `ψ(s) = κ₀ exp(2 i α sin s)` is given explicitly by
    `∂_{κ₀} Δγ(0, α) = (0, 2 π² Re(J₀(2α)), π² Re(H₀(2α)))`. -/
theorem theorem6_se3_first_order_bessel_struve (α : ℝ) :
    HasDerivAt (fun κ₀ : ℝ => twoParamDisp κ₀ α)
      ![0, 2 * Real.pi ^ 2 * (besselJ0 (2 * α : ℂ)).re,
           Real.pi ^ 2 * (struveH0 (2 * α : ℂ)).re] 0 := by
  rw [hasDerivAt_pi]
  let b₁ : ℝ → ℂ := fun s => chenJ (eCurv (α : ℂ)) 0 s
  have hb₁_re : ∀ s : ℝ, 2 * (b₁ s).re = ∫ ξ in (0 : ℝ)..s, Real.cos (2 * α * Real.sin ξ) := by
    intro s
    have hdef : b₁ s = (1 / 2 : ℂ) * ∫ ξ in (0 : ℝ)..s, Complex.exp (2 * Complex.I * (α : ℂ) * (Real.sin ξ : ℂ)) := by
      simp [b₁, chenJ, chenPair, eCurv, twoParamBishopCurvature]
    rw [hdef]
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hhalf, Complex.re_ofReal_mul]
    have hint : IntervalIntegrable (fun ξ : ℝ => Complex.exp (2 * Complex.I * (α : ℂ) * (Real.sin ξ : ℂ)))
        volume 0 s := (by fun_prop : Continuous _).intervalIntegrable 0 s
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm hint
    have hre : (∫ ξ in (0 : ℝ)..s, Complex.exp (2 * Complex.I * (α : ℂ) * (Real.sin ξ : ℂ))).re =
        ∫ ξ in (0 : ℝ)..s, Real.cos (2 * α * Real.sin ξ) := by
      simpa only [Complex.reCLM_apply] using hcomm.symm.trans (by
        congr 1; ext ξ
        have harg : 2 * Complex.I * (α : ℂ) * (Real.sin ξ : ℂ) =
            ((2 * α * Real.sin ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [Complex.reCLM_apply, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero])
    rw [hre]; ring
  have hb₁_im : ∀ s : ℝ, 2 * (b₁ s).im = ∫ ξ in (0 : ℝ)..s, Real.sin (2 * α * Real.sin ξ) := by
    intro s
    have hdef : b₁ s = (1 / 2 : ℂ) * ∫ ξ in (0 : ℝ)..s, Complex.exp (2 * Complex.I * (α : ℂ) * (Real.sin ξ : ℂ)) := by
      simp [b₁, chenJ, chenPair, eCurv, twoParamBishopCurvature]
    rw [hdef]
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hhalf, Complex.im_ofReal_mul]
    have hint : IntervalIntegrable (fun ξ : ℝ => Complex.exp (2 * Complex.I * (α : ℂ) * (Real.sin ξ : ℂ)))
        volume 0 s := (by fun_prop : Continuous _).intervalIntegrable 0 s
    have hcomm := Complex.imCLM.intervalIntegral_comp_comm hint
    have him : (∫ ξ in (0 : ℝ)..s, Complex.exp (2 * Complex.I * (α : ℂ) * (Real.sin ξ : ℂ))).im =
        ∫ ξ in (0 : ℝ)..s, Real.sin (2 * α * Real.sin ξ) := by
      simpa only [Complex.imCLM_apply] using hcomm.symm.trans (by
        congr 1; ext ξ
        have harg : 2 * Complex.I * (α : ℂ) * (Real.sin ξ : ℂ) =
            ((2 * α * Real.sin ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [Complex.imCLM_apply, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero])
    rw [him]; ring
  have hb₁_norm : ∀ s ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖b₁ s‖ ≤ Real.pi := by
    intro s hs
    have hψ_cont : Continuous (eCurv (α : ℂ)) := continuous_eCurv (α : ℂ)
    have hψ_bound : ∀ t, ‖eCurv (α : ℂ) t‖ ≤ 1 := fun t => le_of_eq (norm_eCurv_real α t)
    have hb := (chen_continuous_and_bound_unit _ hψ_cont hψ_bound 0).2.2 s hs |>.2
    simp only [mul_zero, zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hb
    linarith [hs.2]
  have hdisp0 : twoParamDisp 0 α 0 = 2 * Real.pi ∧
      twoParamDisp 0 α 1 = 0 ∧ twoParamDisp 0 α 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · simp [twoParamDisp, spinorTangent, (twoParamA_B_zero α _).1, (twoParamA_B_zero α _).2]
    · simp [twoParamDisp, spinorTangent, (twoParamA_B_zero α _).1, (twoParamA_B_zero α _).2]
    · simp [twoParamDisp, spinorTangent, (twoParamA_B_zero α _).1, (twoParamA_B_zero α _).2]
  have h2pi_nonneg : 0 ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  let E : ℝ := Real.exp Real.pi
  have hE_pos : 0 < E := Real.exp_pos Real.pi
  intro i
  fin_cases i
  · -- Component 0 (x-displacement): derivative is 0
    change HasDerivAt (fun κ₀ : ℝ => twoParamDisp κ₀ α 0) 0 0
    apply hasDerivAt_zero_of_quad_bound (C := 2 * Real.pi * (2 * E + E ^ 2 + (Real.pi + E) ^ 2))
      (by positivity)
    intro κ₀ hκ
    rw [hdisp0.1, zero_mul, sub_zero]
    have hcontAB := continuousOn_twoParamA_B κ₀ α
    have hintT : IntervalIntegrable
        (fun s : ℝ => spinorTangent (twoParamA κ₀ α s) (twoParamB κ₀ α s) 0)
        volume 0 (2 * Real.pi) := by
      apply ContinuousOn.intervalIntegrable_of_Icc h2pi_nonneg
      simp only [spinorTangent, Matrix.cons_val_zero]
      exact (Complex.continuous_normSq.comp_continuousOn hcontAB.1).sub
        (Complex.continuous_normSq.comp_continuousOn hcontAB.2)
    have hdiff_int : twoParamDisp κ₀ α 0 - 2 * Real.pi =
        ∫ s in (0 : ℝ)..(2 * Real.pi),
          (spinorTangent (twoParamA κ₀ α s) (twoParamB κ₀ α s) 0 - 1) := by
      unfold twoParamDisp
      rw [intervalIntegral.integral_sub hintT intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    rw [hdiff_int]
    have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
        ‖spinorTangent (twoParamA κ₀ α s) (twoParamB κ₀ α s) 0 - 1‖ ≤
          (2 * E + E ^ 2 + (Real.pi + E) ^ 2) * κ₀ ^ 2 := by
      intro s hs
      rw [Set.uIoc_of_le h2pi_nonneg] at hs
      have hs_icc : s ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨le_of_lt hs.1, hs.2⟩
      obtain ⟨hA, hB⟩ := twoParamA_B_taylor_bounds κ₀ α hκ s hs_icc
      set a := twoParamA κ₀ α s
      set b := twoParamB κ₀ α s
      have hA_sq : |Complex.normSq a - 1| ≤ (2 * E + E ^ 2) * κ₀ ^ 2 := by
        have hns : Complex.normSq a = ‖a‖ ^ 2 := Complex.normSq_eq_norm_sq a
        rw [hns]
        have hdiff_n : |‖a‖ - 1| ≤ E * κ₀ ^ 2 := by
          calc |‖a‖ - 1| = |‖a‖ - ‖(1 : ℂ)‖| := by simp
            _ ≤ ‖a - 1‖ := abs_norm_sub_norm_le a 1
            _ ≤ E * κ₀ ^ 2 := hA
        have hsum_n : ‖a‖ + 1 ≤ 2 + E * κ₀ ^ 2 := by
          have := (abs_le.mp hdiff_n).2; linarith
        have hκ2_le : κ₀ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg κ₀]
        have hprod : |‖a‖ ^ 2 - 1| = |‖a‖ - 1| * (‖a‖ + 1) := by
          rw [show ‖a‖ ^ 2 - 1 = (‖a‖ - 1) * (‖a‖ + 1) by ring, abs_mul,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖a‖ + 1)]
        rw [hprod]
        calc |‖a‖ - 1| * (‖a‖ + 1)
            ≤ (E * κ₀ ^ 2) * (2 + E * κ₀ ^ 2) := by
              gcongr
          _ ≤ (E * κ₀ ^ 2) * (2 + E * 1) := by gcongr
          _ = (2 * E + E ^ 2) * κ₀ ^ 2 := by ring
      have hB_norm : ‖b‖ ≤ (Real.pi + E) * |κ₀| := by
        have hκ3 : |κ₀| ^ 3 ≤ |κ₀| := by
          calc |κ₀| ^ 3 = |κ₀| * |κ₀| ^ 2 := by ring
            _ ≤ |κ₀| * 1 := by gcongr; exact pow_le_one₀ (abs_nonneg κ₀) hκ
            _ = |κ₀| := mul_one _
        calc ‖b‖ = ‖(b - (κ₀ : ℂ) * b₁ s) + (κ₀ : ℂ) * b₁ s‖ := by ring_nf
          _ ≤ ‖b - (κ₀ : ℂ) * b₁ s‖ + ‖(κ₀ : ℂ) * b₁ s‖ := norm_add_le _ _
          _ ≤ E * |κ₀| ^ 3 + |κ₀| * Real.pi := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              gcongr
              exact hb₁_norm s hs_icc
          _ ≤ E * |κ₀| + |κ₀| * Real.pi := by gcongr
          _ = (Real.pi + E) * |κ₀| := by ring
      have hB_sq : Complex.normSq b ≤ (Real.pi + E) ^ 2 * κ₀ ^ 2 := by
        rw [Complex.normSq_eq_norm_sq]
        have hsq := mul_self_le_mul_self (norm_nonneg b) hB_norm
        nlinarith [sq_abs κ₀]
      simp only [spinorTangent, Matrix.cons_val_zero, Real.norm_eq_abs]
      have htri : |Complex.normSq a - Complex.normSq b - 1| ≤
          |Complex.normSq a - 1| + Complex.normSq b := by
        have hnn : 0 ≤ Complex.normSq b := Complex.normSq_nonneg b
        calc |Complex.normSq a - Complex.normSq b - 1|
            = |(Complex.normSq a - 1) - Complex.normSq b| := by ring_nf
          _ ≤ |Complex.normSq a - 1| + |Complex.normSq b| := abs_sub _ _
          _ = |Complex.normSq a - 1| + Complex.normSq b := by rw [abs_of_nonneg hnn]
      linarith
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg h2pi_nonneg] at hnorm
    linarith
  · -- Component 1 (y-displacement): derivative is 2 π² Re(J₀(2α))
    change HasDerivAt (fun κ₀ : ℝ => twoParamDisp κ₀ α 1)
      (2 * Real.pi ^ 2 * (besselJ0 (2 * α : ℂ)).re) 0
    apply hasDerivAt_zero_of_quad_bound (C := 2 * Real.pi * (2 * (E + E * Real.pi + E ^ 2)))
      (by positivity)
    intro κ₀ hκ
    rw [hdisp0.2.1, sub_zero, ← se3_first_order_y α]
    have hcontAB := continuousOn_twoParamA_B κ₀ α
    have hintT : IntervalIntegrable
        (fun s : ℝ => spinorTangent (twoParamA κ₀ α s) (twoParamB κ₀ α s) 1)
        volume 0 (2 * Real.pi) := by
      apply ContinuousOn.intervalIntegrable_of_Icc h2pi_nonneg
      simp only [spinorTangent, Matrix.cons_val_one, Matrix.head_cons]
      exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
        ((Complex.continuous_conj.comp_continuousOn hcontAB.1).mul hcontAB.2))
    have hlin_int : κ₀ * (∫ s in (0 : ℝ)..(2 * Real.pi), ∫ ξ in (0 : ℝ)..s, Real.cos (2 * α * Real.sin ξ)) =
        ∫ s in (0 : ℝ)..(2 * Real.pi), κ₀ * (2 * (b₁ s).re) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext s; rw [hb₁_re s]
    have hintL : IntervalIntegrable (fun s : ℝ => κ₀ * (2 * (b₁ s).re)) volume 0 (2 * Real.pi) := by
      have hψ_cont : Continuous (eCurv (α : ℂ)) := continuous_eCurv (α : ℂ)
      have hψ_bound : ∀ t, ‖eCurv (α : ℂ) t‖ ≤ 1 := fun t => le_of_eq (norm_eCurv_real α t)
      have hb₁_cont : Continuous b₁ := (chen_continuous_and_bound_unit _ hψ_cont hψ_bound 0).2.1
      exact (continuous_const.mul (continuous_const.mul (Complex.continuous_re.comp hb₁_cont))).intervalIntegrable 0 (2 * Real.pi)
    have hdiff_int : twoParamDisp κ₀ α 1 -
        (∫ s in (0 : ℝ)..(2 * Real.pi), ∫ ξ in (0 : ℝ)..s, Real.cos (2 * α * Real.sin ξ)) * κ₀ =
        ∫ s in (0 : ℝ)..(2 * Real.pi),
          (spinorTangent (twoParamA κ₀ α s) (twoParamB κ₀ α s) 1 - κ₀ * (2 * (b₁ s).re)) := by
      rw [mul_comm _ κ₀, hlin_int]
      unfold twoParamDisp
      exact (intervalIntegral.integral_sub hintT hintL).symm
    rw [hdiff_int]
    have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
        ‖spinorTangent (twoParamA κ₀ α s) (twoParamB κ₀ α s) 1 - κ₀ * (2 * (b₁ s).re)‖ ≤
          2 * (E + E * Real.pi + E ^ 2) * κ₀ ^ 2 := by
      intro s hs
      rw [Set.uIoc_of_le h2pi_nonneg] at hs
      have hs_icc : s ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨le_of_lt hs.1, hs.2⟩
      obtain ⟨hA, hB⟩ := twoParamA_B_taylor_bounds κ₀ α hκ s hs_icc
      set a := twoParamA κ₀ α s
      set b := twoParamB κ₀ α s
      have hdecomp : starRingEnd ℂ a * b - (κ₀ : ℂ) * b₁ s =
          (b - (κ₀ : ℂ) * b₁ s) + starRingEnd ℂ (a - 1) * ((κ₀ : ℂ) * b₁ s) +
            starRingEnd ℂ (a - 1) * (b - (κ₀ : ℂ) * b₁ s) := by
        rw [map_sub, map_one]; ring
      have hκ3 : |κ₀| ^ 3 ≤ κ₀ ^ 2 := by
        rw [← sq_abs]
        calc |κ₀| ^ 3 = |κ₀| ^ 2 * |κ₀| := by ring
          _ ≤ |κ₀| ^ 2 * 1 := by gcongr
          _ = |κ₀| ^ 2 := mul_one _
      have hκ2_1 : κ₀ ^ 2 * |κ₀| ≤ κ₀ ^ 2 := by
        calc κ₀ ^ 2 * |κ₀| ≤ κ₀ ^ 2 * 1 := by gcongr
          _ = κ₀ ^ 2 := mul_one _
      have hκ2_3 : κ₀ ^ 2 * |κ₀| ^ 3 ≤ κ₀ ^ 2 := by
        calc κ₀ ^ 2 * |κ₀| ^ 3 ≤ κ₀ ^ 2 * 1 := by gcongr; exact pow_le_one₀ (abs_nonneg κ₀) hκ
          _ = κ₀ ^ 2 := mul_one _
      have hnorm_diff : ‖starRingEnd ℂ a * b - (κ₀ : ℂ) * b₁ s‖ ≤ (E + E * Real.pi + E ^ 2) * κ₀ ^ 2 := by
        rw [hdecomp]
        have h1 : ‖b - (κ₀ : ℂ) * b₁ s‖ ≤ E * κ₀ ^ 2 := le_trans hB (by gcongr)
        have h2 : ‖starRingEnd ℂ (a - 1) * ((κ₀ : ℂ) * b₁ s)‖ ≤ E * Real.pi * κ₀ ^ 2 := by
          rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc ‖a - 1‖ * (|κ₀| * ‖b₁ s‖)
              ≤ (E * κ₀ ^ 2) * (|κ₀| * Real.pi) := by gcongr; exact hb₁_norm s hs_icc
            _ = E * Real.pi * (κ₀ ^ 2 * |κ₀|) := by ring
            _ ≤ E * Real.pi * κ₀ ^ 2 := by gcongr
        have h3 : ‖starRingEnd ℂ (a - 1) * (b - (κ₀ : ℂ) * b₁ s)‖ ≤ E ^ 2 * κ₀ ^ 2 := by
          rw [norm_mul, Complex.norm_conj]
          calc ‖a - 1‖ * ‖b - (κ₀ : ℂ) * b₁ s‖
              ≤ (E * κ₀ ^ 2) * (E * |κ₀| ^ 3) := by gcongr
            _ = E ^ 2 * (κ₀ ^ 2 * |κ₀| ^ 3) := by ring
            _ ≤ E ^ 2 * κ₀ ^ 2 := by gcongr
        calc ‖(b - (κ₀ : ℂ) * b₁ s) + starRingEnd ℂ (a - 1) * ((κ₀ : ℂ) * b₁ s) +
                starRingEnd ℂ (a - 1) * (b - (κ₀ : ℂ) * b₁ s)‖
            ≤ ‖(b - (κ₀ : ℂ) * b₁ s) + starRingEnd ℂ (a - 1) * ((κ₀ : ℂ) * b₁ s)‖ +
                ‖starRingEnd ℂ (a - 1) * (b - (κ₀ : ℂ) * b₁ s)‖ := norm_add_le _ _
          _ ≤ ‖b - (κ₀ : ℂ) * b₁ s‖ + ‖starRingEnd ℂ (a - 1) * ((κ₀ : ℂ) * b₁ s)‖ +
                ‖starRingEnd ℂ (a - 1) * (b - (κ₀ : ℂ) * b₁ s)‖ := by gcongr; exact norm_add_le _ _
          _ ≤ E * κ₀ ^ 2 + E * Real.pi * κ₀ ^ 2 + E ^ 2 * κ₀ ^ 2 := by linarith
          _ = (E + E * Real.pi + E ^ 2) * κ₀ ^ 2 := by ring
      simp only [spinorTangent, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero, Real.norm_eq_abs]
      have hre_eq : 2 * (starRingEnd ℂ a * b).re - κ₀ * (2 * (b₁ s).re) =
          2 * (starRingEnd ℂ a * b - (κ₀ : ℂ) * b₁ s).re := by
        rw [Complex.sub_re, Complex.re_ofReal_mul]; ring
      rw [hre_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc 2 * |(starRingEnd ℂ a * b - (κ₀ : ℂ) * b₁ s).re|
          ≤ 2 * ‖starRingEnd ℂ a * b - (κ₀ : ℂ) * b₁ s‖ := by
            gcongr; exact Complex.abs_re_le_norm _
        _ ≤ 2 * ((E + E * Real.pi + E ^ 2) * κ₀ ^ 2) := by gcongr
        _ = 2 * (E + E * Real.pi + E ^ 2) * κ₀ ^ 2 := by ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg h2pi_nonneg] at hnorm
    linarith
  · -- Component 2 (z-displacement): derivative is π² Re(H₀(2α))
    change HasDerivAt (fun κ₀ : ℝ => twoParamDisp κ₀ α 2)
      (Real.pi ^ 2 * (struveH0 (2 * α : ℂ)).re) 0
    apply hasDerivAt_zero_of_quad_bound (C := 2 * Real.pi * (2 * (E + E * Real.pi + E ^ 2)))
      (by positivity)
    intro κ₀ hκ
    rw [hdisp0.2.2, sub_zero, ← se3_first_order_z α]
    have hcontAB := continuousOn_twoParamA_B κ₀ α
    have hintT : IntervalIntegrable
        (fun s : ℝ => spinorTangent (twoParamA κ₀ α s) (twoParamB κ₀ α s) 2)
        volume 0 (2 * Real.pi) := by
      apply ContinuousOn.intervalIntegrable_of_Icc h2pi_nonneg
      simp only [spinorTangent, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      exact continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
        ((Complex.continuous_conj.comp_continuousOn hcontAB.1).mul hcontAB.2))
    have hlin_int : κ₀ * (∫ s in (0 : ℝ)..(2 * Real.pi), ∫ ξ in (0 : ℝ)..s, Real.sin (2 * α * Real.sin ξ)) =
        ∫ s in (0 : ℝ)..(2 * Real.pi), κ₀ * (2 * (b₁ s).im) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext s; rw [hb₁_im s]
    have hintL : IntervalIntegrable (fun s : ℝ => κ₀ * (2 * (b₁ s).im)) volume 0 (2 * Real.pi) := by
      have hψ_cont : Continuous (eCurv (α : ℂ)) := continuous_eCurv (α : ℂ)
      have hψ_bound : ∀ t, ‖eCurv (α : ℂ) t‖ ≤ 1 := fun t => le_of_eq (norm_eCurv_real α t)
      have hb₁_cont : Continuous b₁ := (chen_continuous_and_bound_unit _ hψ_cont hψ_bound 0).2.1
      exact (continuous_const.mul (continuous_const.mul (Complex.continuous_im.comp hb₁_cont))).intervalIntegrable 0 (2 * Real.pi)
    have hdiff_int : twoParamDisp κ₀ α 2 -
        (∫ s in (0 : ℝ)..(2 * Real.pi), ∫ ξ in (0 : ℝ)..s, Real.sin (2 * α * Real.sin ξ)) * κ₀ =
        ∫ s in (0 : ℝ)..(2 * Real.pi),
          (spinorTangent (twoParamA κ₀ α s) (twoParamB κ₀ α s) 2 - κ₀ * (2 * (b₁ s).im)) := by
      rw [mul_comm _ κ₀, hlin_int]
      unfold twoParamDisp
      exact (intervalIntegral.integral_sub hintT hintL).symm
    rw [hdiff_int]
    have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
        ‖spinorTangent (twoParamA κ₀ α s) (twoParamB κ₀ α s) 2 - κ₀ * (2 * (b₁ s).im)‖ ≤
          2 * (E + E * Real.pi + E ^ 2) * κ₀ ^ 2 := by
      intro s hs
      rw [Set.uIoc_of_le h2pi_nonneg] at hs
      have hs_icc : s ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨le_of_lt hs.1, hs.2⟩
      obtain ⟨hA, hB⟩ := twoParamA_B_taylor_bounds κ₀ α hκ s hs_icc
      set a := twoParamA κ₀ α s
      set b := twoParamB κ₀ α s
      have hdecomp : starRingEnd ℂ a * b - (κ₀ : ℂ) * b₁ s =
          (b - (κ₀ : ℂ) * b₁ s) + starRingEnd ℂ (a - 1) * ((κ₀ : ℂ) * b₁ s) +
            starRingEnd ℂ (a - 1) * (b - (κ₀ : ℂ) * b₁ s) := by
        rw [map_sub, map_one]; ring
      have hκ3 : |κ₀| ^ 3 ≤ κ₀ ^ 2 := by
        rw [← sq_abs]
        calc |κ₀| ^ 3 = |κ₀| ^ 2 * |κ₀| := by ring
          _ ≤ |κ₀| ^ 2 * 1 := by gcongr
          _ = |κ₀| ^ 2 := mul_one _
      have hκ2_1 : κ₀ ^ 2 * |κ₀| ≤ κ₀ ^ 2 := by
        calc κ₀ ^ 2 * |κ₀| ≤ κ₀ ^ 2 * 1 := by gcongr
          _ = κ₀ ^ 2 := mul_one _
      have hκ2_3 : κ₀ ^ 2 * |κ₀| ^ 3 ≤ κ₀ ^ 2 := by
        calc κ₀ ^ 2 * |κ₀| ^ 3 ≤ κ₀ ^ 2 * 1 := by gcongr; exact pow_le_one₀ (abs_nonneg κ₀) hκ
          _ = κ₀ ^ 2 := mul_one _
      have hnorm_diff : ‖starRingEnd ℂ a * b - (κ₀ : ℂ) * b₁ s‖ ≤ (E + E * Real.pi + E ^ 2) * κ₀ ^ 2 := by
        rw [hdecomp]
        have h1 : ‖b - (κ₀ : ℂ) * b₁ s‖ ≤ E * κ₀ ^ 2 := le_trans hB (by gcongr)
        have h2 : ‖starRingEnd ℂ (a - 1) * ((κ₀ : ℂ) * b₁ s)‖ ≤ E * Real.pi * κ₀ ^ 2 := by
          rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc ‖a - 1‖ * (|κ₀| * ‖b₁ s‖)
              ≤ (E * κ₀ ^ 2) * (|κ₀| * Real.pi) := by gcongr; exact hb₁_norm s hs_icc
            _ = E * Real.pi * (κ₀ ^ 2 * |κ₀|) := by ring
            _ ≤ E * Real.pi * κ₀ ^ 2 := by gcongr
        have h3 : ‖starRingEnd ℂ (a - 1) * (b - (κ₀ : ℂ) * b₁ s)‖ ≤ E ^ 2 * κ₀ ^ 2 := by
          rw [norm_mul, Complex.norm_conj]
          calc ‖a - 1‖ * ‖b - (κ₀ : ℂ) * b₁ s‖
              ≤ (E * κ₀ ^ 2) * (E * |κ₀| ^ 3) := by gcongr
            _ = E ^ 2 * (κ₀ ^ 2 * |κ₀| ^ 3) := by ring
            _ ≤ E ^ 2 * κ₀ ^ 2 := by gcongr
        calc ‖(b - (κ₀ : ℂ) * b₁ s) + starRingEnd ℂ (a - 1) * ((κ₀ : ℂ) * b₁ s) +
                starRingEnd ℂ (a - 1) * (b - (κ₀ : ℂ) * b₁ s)‖
            ≤ ‖(b - (κ₀ : ℂ) * b₁ s) + starRingEnd ℂ (a - 1) * ((κ₀ : ℂ) * b₁ s)‖ +
                ‖starRingEnd ℂ (a - 1) * (b - (κ₀ : ℂ) * b₁ s)‖ := norm_add_le _ _
          _ ≤ ‖b - (κ₀ : ℂ) * b₁ s‖ + ‖starRingEnd ℂ (a - 1) * ((κ₀ : ℂ) * b₁ s)‖ +
                ‖starRingEnd ℂ (a - 1) * (b - (κ₀ : ℂ) * b₁ s)‖ := by gcongr; exact norm_add_le _ _
          _ ≤ E * κ₀ ^ 2 + E * Real.pi * κ₀ ^ 2 + E ^ 2 * κ₀ ^ 2 := by linarith
          _ = (E + E * Real.pi + E ^ 2) * κ₀ ^ 2 := by ring
      simp only [spinorTangent, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
      have him_eq : 2 * (starRingEnd ℂ a * b).im - κ₀ * (2 * (b₁ s).im) =
          2 * (starRingEnd ℂ a * b - (κ₀ : ℂ) * b₁ s).im := by
        rw [Complex.sub_im, Complex.im_ofReal_mul]; ring
      rw [him_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc 2 * |(starRingEnd ℂ a * b - (κ₀ : ℂ) * b₁ s).im|
          ≤ 2 * ‖starRingEnd ℂ a * b - (κ₀ : ℂ) * b₁ s‖ := by
            gcongr; exact Complex.abs_im_le_norm _
        _ ≤ 2 * ((E + E * Real.pi + E ^ 2) * κ₀ ^ 2) := by gcongr
        _ = 2 * (E + E * Real.pi + E ^ 2) * κ₀ ^ 2 := by ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg h2pi_nonneg] at hnorm
    linarith

-- ============================================================================
-- Section 3: Infinite Spectral Genus (Exclusion from Grinevich–Schmidt 1997)
-- ============================================================================


private lemma integral_exp_int_mul_I (r : ℤ) :
    (1 / (2 * Real.pi : ℂ)) * ∫ s in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (r : ℂ) * (s : ℂ)) = if r = 0 then 1 else 0 := by
  split_ifs with hr
  · subst hr
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    field_simp [hpi]
  · have hrC : (r : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hr
    have hIr : Complex.I * (r : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hrC
    let F : ℝ → ℂ := fun s => Complex.exp (Complex.I * (r : ℂ) * (s : ℂ)) / (Complex.I * (r : ℂ))
    have hF : ∀ s ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (Complex.I * (r : ℂ) * (s : ℂ))) s := by
      intro s _
      have hlin : HasDerivAt (fun t : ℝ => Complex.I * (r : ℂ) * (t : ℂ)) (Complex.I * (r : ℂ)) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (Complex.I * (r : ℂ))
      have hexp := (hlin.cexp).div_const (Complex.I * (r : ℂ))
      convert hexp using 1
      field_simp [hIr]
    have hint : IntervalIntegrable (fun s : ℝ => Complex.exp (Complex.I * (r : ℂ) * (s : ℂ)))
        volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
    rw [hftc]
    have h2pi : Complex.exp (Complex.I * (r : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : Complex.I * (r : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (r : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hF2pi : F (2 * Real.pi) = 1 / (Complex.I * (r : ℂ)) := by
      dsimp only [F]; rw [h2pi]
    have hF0 : F 0 = 1 / (Complex.I * (r : ℂ)) := by
      dsimp only [F]; simp
    rw [hF2pi, hF0, sub_self, mul_zero]

private lemma fourier_sin_pow (m n : ℕ) (z : ℂ) :
    (1 / (2 * Real.pi : ℂ)) * ∫ s in (0 : ℝ)..(2 * Real.pi),
      ((Complex.I * z * (Real.sin s : ℂ)) ^ m / (Nat.factorial m : ℂ)) *
        Complex.exp (-(Complex.I * (n : ℂ) * (s : ℂ))) =
    if n ≤ m ∧ (m - n) % 2 = 0 then
      ((-1 : ℂ) ^ ((m - n) / 2) /
        ((Nat.factorial ((m - n) / 2) : ℂ) * (Nat.factorial (n + (m - n) / 2) : ℂ))) *
        (z / 2) ^ m
    else 0 := by
  have hsin_exp : ∀ s : ℝ,
      Complex.I * z * (Real.sin s : ℂ) =
        (z / 2) * (Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (-(Complex.I * (s : ℂ)))) := by
    intro s
    rw [Complex.ofReal_sin, Complex.sin]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have h1 : (s : ℂ) * Complex.I = Complex.I * (s : ℂ) := mul_comm _ _
    have h2 : -(s : ℂ) * Complex.I = -(Complex.I * (s : ℂ)) := by ring
    rw [h1, h2]
    field_simp [hI]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hbinom : ∀ s : ℝ,
      ((Complex.I * z * (Real.sin s : ℂ)) ^ m / (Nat.factorial m : ℂ)) *
        Complex.exp (-(Complex.I * (n : ℂ) * (s : ℂ))) =
      ((z / 2) ^ m / (Nat.factorial m : ℂ)) *
        ∑ k ∈ Finset.range (m + 1),
          ((m.choose k : ℂ) * (-1 : ℂ) ^ k) *
            Complex.exp (Complex.I * ((((m : ℤ) - 2 * (k : ℤ) - (n : ℤ)) : ℤ) : ℂ) * (s : ℂ)) := by
    intro s
    rw [hsin_exp s, mul_pow, sub_eq_add_neg, add_pow]
    have hsum_eq :
        ∑ k ∈ Finset.range (m + 1),
          (Complex.exp (Complex.I * (s : ℂ)) ^ k * (-Complex.exp (-(Complex.I * (s : ℂ)))) ^ (m - k) *
            (m.choose k : ℂ)) * Complex.exp (-(Complex.I * (n : ℂ) * (s : ℂ))) =
        ∑ k ∈ Finset.range (m + 1),
          ((m.choose k : ℂ) * (-1 : ℂ) ^ k) *
            Complex.exp (Complex.I * ((((m : ℤ) - 2 * (k : ℤ) - (n : ℤ)) : ℤ) : ℂ) * (s : ℂ)) := by
      have href := Finset.sum_range_reflect
        (fun k => (Complex.exp (Complex.I * (s : ℂ)) ^ k *
          (-Complex.exp (-(Complex.I * (s : ℂ)))) ^ (m - k) * (m.choose k : ℂ)) *
          Complex.exp (-(Complex.I * (n : ℂ) * (s : ℂ)))) (m + 1)
      rw [← href]
      apply Finset.sum_congr rfl
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub1 : m + 1 - 1 - k = m - k := by omega
      have hsub2 : m - (m - k) = k := Nat.sub_sub_self hkm
      rw [hsub1, hsub2, Nat.choose_symm hkm, neg_eq_neg_one_mul, mul_pow]
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have harg : ↑(m - k) * (Complex.I * (s : ℂ)) + ↑k * -(Complex.I * (s : ℂ)) +
          -(Complex.I * (n : ℂ) * (s : ℂ)) =
          Complex.I * ((((m : ℤ) - 2 * (k : ℤ) - (n : ℤ)) : ℤ) : ℂ) * (s : ℂ) := by
        have hcast : ((m - k : ℕ) : ℂ) = (m : ℂ) - (k : ℂ) := Nat.cast_sub hkm
        rw [hcast]
        push_cast
        ring
      calc Complex.exp (↑(m - k) * (Complex.I * ↑s)) *
            ((-1 : ℂ) ^ k * Complex.exp (↑k * -(Complex.I * ↑s))) * ↑(m.choose k) *
            Complex.exp (-(Complex.I * ↑n * ↑s))
          = (↑(m.choose k) * (-1 : ℂ) ^ k) *
            (Complex.exp (↑(m - k) * (Complex.I * ↑s)) * Complex.exp (↑k * -(Complex.I * ↑s)) *
              Complex.exp (-(Complex.I * ↑n * ↑s))) := by ring
        _ = (↑(m.choose k) * (-1 : ℂ) ^ k) *
            Complex.exp (↑(m - k) * (Complex.I * ↑s) + ↑k * -(Complex.I * ↑s) +
              -(Complex.I * ↑n * ↑s)) := by rw [← Complex.exp_add, ← Complex.exp_add]
        _ = (↑(m.choose k) * (-1 : ℂ) ^ k) *
            Complex.exp (Complex.I * ↑((m : ℤ) - 2 * ↑k - ↑n) * ↑s) := by rw [harg]
    have hlhs :
        (z / 2) ^ m * (∑ x ∈ Finset.range (m + 1),
          Complex.exp (Complex.I * (s : ℂ)) ^ x * (-Complex.exp (-(Complex.I * (s : ℂ)))) ^ (m - x) *
            ↑(m.choose x)) * Complex.exp (-(Complex.I * ↑n * ↑s)) / ↑m.factorial =
        ((z / 2) ^ m / ↑m.factorial) *
          ∑ x ∈ Finset.range (m + 1),
            (Complex.exp (Complex.I * (s : ℂ)) ^ x * (-Complex.exp (-(Complex.I * (s : ℂ)))) ^ (m - x) *
              ↑(m.choose x)) * Complex.exp (-(Complex.I * ↑n * ↑s)) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    calc (z / 2) ^ m *
          (∑ x ∈ Finset.range (m + 1),
            Complex.exp (Complex.I * ↑s) ^ x * (-Complex.exp (-(Complex.I * ↑s))) ^ (m - x) *
              ↑(m.choose x)) / ↑m.factorial * Complex.exp (-(Complex.I * ↑n * ↑s))
        = (z / 2) ^ m *
          (∑ x ∈ Finset.range (m + 1),
            Complex.exp (Complex.I * ↑s) ^ x * (-Complex.exp (-(Complex.I * ↑s))) ^ (m - x) *
              ↑(m.choose x)) * Complex.exp (-(Complex.I * ↑n * ↑s)) / ↑m.factorial := by ring
      _ = ((z / 2) ^ m / ↑m.factorial) *
          ∑ x ∈ Finset.range (m + 1),
            (Complex.exp (Complex.I * ↑s) ^ x * (-Complex.exp (-(Complex.I * ↑s))) ^ (m - x) *
              ↑(m.choose x)) * Complex.exp (-(Complex.I * ↑n * ↑s)) := hlhs
      _ = ((z / 2) ^ m / ↑m.factorial) *
          ∑ k ∈ Finset.range (m + 1),
            (↑(m.choose k) * (-1) ^ k) *
              Complex.exp (Complex.I * ↑((m : ℤ) - 2 * ↑k - ↑n) * ↑s) := by rw [hsum_eq]
  have hint_eq :
      (1 / (2 * Real.pi : ℂ)) * ∫ s in (0 : ℝ)..(2 * Real.pi),
        ((Complex.I * z * (Real.sin s : ℂ)) ^ m / (Nat.factorial m : ℂ)) *
          Complex.exp (-(Complex.I * (n : ℂ) * (s : ℂ))) =
      ((z / 2) ^ m / (Nat.factorial m : ℂ)) *
        ∑ k ∈ Finset.range (m + 1),
          ((m.choose k : ℂ) * (-1 : ℂ) ^ k) *
            (if ((m : ℤ) - 2 * (k : ℤ) - (n : ℤ)) = 0 then (1 : ℂ) else 0) := by
    simp_rw [hbinom]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum]
    · rw [← mul_assoc, mul_comm (1 / (2 * Real.pi : ℂ)), mul_assoc, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (1 / (2 * Real.pi : ℂ)),
          mul_assoc, integral_exp_int_mul_I]
    · intro k _
      exact (by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
  rw [hint_eq]
  split_ifs with h
  · obtain ⟨hnm, heven⟩ := h
    set k₀ : ℕ := (m - n) / 2
    have hk₀_eq : m = n + 2 * k₀ := by omega
    have hk₀_mem : k₀ ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single k₀]
    · have hzero : ((m : ℤ) - 2 * (k₀ : ℤ) - (n : ℤ)) = 0 := by omega
      rw [if_pos hzero, mul_one]
      have hchoose_nat : m.choose k₀ * (k₀.factorial * (m - k₀).factorial) = m.factorial := by
        rw [← mul_assoc]
        exact Nat.choose_mul_factorial_mul_factorial (by omega : k₀ ≤ m)
      have hchoose : (m.choose k₀ : ℂ) * ((Nat.factorial k₀ : ℂ) * (Nat.factorial (n + k₀) : ℂ)) =
          (Nat.factorial m : ℂ) := by
        have hmk : m - k₀ = n + k₀ := by omega
        rw [hmk] at hchoose_nat
        exact_mod_cast hchoose_nat
      have hfm : (Nat.factorial m : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
      have hfk : (Nat.factorial k₀ : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k₀
      have hfnk : (Nat.factorial (n + k₀) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n + k₀)
      have hratio : (m.choose k₀ : ℂ) / (Nat.factorial m : ℂ) =
          1 / ((Nat.factorial k₀ : ℂ) * (Nat.factorial (n + k₀) : ℂ)) := by
        field_simp [hfm, hfk, hfnk]
        exact hchoose
      calc ((z / 2) ^ m / (Nat.factorial m : ℂ)) * ((m.choose k₀ : ℂ) * (-1 : ℂ) ^ k₀)
          = ((m.choose k₀ : ℂ) / (Nat.factorial m : ℂ)) * (-1 : ℂ) ^ k₀ * (z / 2) ^ m := by ring
        _ = (1 / ((Nat.factorial k₀ : ℂ) * (Nat.factorial (n + k₀) : ℂ))) * (-1 : ℂ) ^ k₀ * (z / 2) ^ m := by
            rw [hratio]
        _ = ((-1 : ℂ) ^ k₀ / ((Nat.factorial k₀ : ℂ) * (Nat.factorial (n + k₀) : ℂ))) * (z / 2) ^ m := by ring
    · intro k _ hne
      have hnz : ((m : ℤ) - 2 * (k : ℤ) - (n : ℤ)) ≠ 0 := by omega
      rw [if_neg hnz, mul_zero]
    · intro hnot; exact absurd hk₀_mem hnot
  · have hsum0 :
        ∑ k ∈ Finset.range (m + 1),
          ((m.choose k : ℂ) * (-1 : ℂ) ^ k) *
            (if ((m : ℤ) - 2 * (k : ℤ) - (n : ℤ)) = 0 then (1 : ℂ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hnz : ((m : ℤ) - 2 * (k : ℤ) - (n : ℤ)) ≠ 0 := by omega
      rw [if_neg hnz, mul_zero]
    rw [hsum0, mul_zero]

/-- **Bessel `J_n` equals the `n`-th Fourier-spectral coefficient of `exp(i z sin s)`:**
    `besselJNat n z = (1 / (2π)) ∫₀^{2π} exp(i (z sin s - n s)) ds`. -/
theorem besselJNat_eq_fourier_coeff (n : ℕ) (z : ℂ) :
    besselJNat n z = (1 / (2 * Real.pi : ℂ)) *
      ∫ s in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (z * (Real.sin s : ℂ) - (n : ℂ) * (s : ℂ))) := by
  let f : ℕ → ℝ → ℂ := fun m s =>
    ((Complex.I * z * (Real.sin s : ℂ)) ^ m / (Nat.factorial m : ℂ)) *
      Complex.exp (-(Complex.I * (n : ℂ) * (s : ℂ)))
  have hpt : ∀ s : ℝ,
      Complex.exp (Complex.I * (z * (Real.sin s : ℂ) - (n : ℂ) * (s : ℂ))) = ∑' m : ℕ, f m s := by
    intro s
    have hsplit : Complex.exp (Complex.I * (z * (Real.sin s : ℂ) - (n : ℂ) * (s : ℂ))) =
        Complex.exp (Complex.I * z * (Real.sin s : ℂ)) *
          Complex.exp (-(Complex.I * (n : ℂ) * (s : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hsplit]
    have hexp_ser : Complex.exp (Complex.I * z * (Real.sin s : ℂ)) =
        ∑' m : ℕ, (Complex.I * z * (Real.sin s : ℂ)) ^ m / (Nat.factorial m : ℂ) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    rw [hexp_ser, ← tsum_mul_right]
  have hf_norm_le : ∀ m : ℕ, ∀ s : ℝ, ‖f m s‖ ≤ ‖z‖ ^ m / (Nat.factorial m : ℝ) := by
    intro m s
    dsimp only [f]
    have hexp_norm : ‖Complex.exp (-(Complex.I * (n : ℂ) * (s : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (-(Complex.I * (n : ℂ) * (s : ℂ))).re = 0 := by
        have harg : -(Complex.I * (n : ℂ) * (s : ℂ)) = ((-(n * s : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg]; simp
      rw [hre, Real.exp_zero]
    rw [norm_mul, hexp_norm, mul_one, norm_div, norm_pow, norm_mul, norm_mul,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    have hsin : ‖z‖ * |Real.sin s| ≤ ‖z‖ := by
      calc ‖z‖ * |Real.sin s| ≤ ‖z‖ * 1 := by gcongr; exact Real.abs_sin_le_one s
        _ = ‖z‖ := mul_one _
    gcongr
  have h2pi_nonneg : 0 ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hswap :
      (∫ s in (0 : ℝ)..(2 * Real.pi), ∑' m : ℕ, f m s) =
        ∑' m : ℕ, ∫ s in (0 : ℝ)..(2 * Real.pi), f m s := by
    simp_rw [intervalIntegral.integral_of_le h2pi_nonneg]
    have hmeas : ∀ m : ℕ, AEStronglyMeasurable (f m) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
      fun m => (by fun_prop : Continuous (f m)).aestronglyMeasurable
    have hlintegral : (∑' m : ℕ, ∫⁻ s in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f m s‖ₑ) ≠ ⊤ := by
      have hterm : ∀ m : ℕ,
          (∫⁻ s in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f m s‖ₑ) ≤
            ENNReal.ofReal (2 * Real.pi * (‖z‖ ^ m / (Nat.factorial m : ℝ))) := by
        intro m
        calc ∫⁻ s in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f m s‖ₑ
            ≤ ∫⁻ _s in Set.Ioc (0 : ℝ) (2 * Real.pi),
                ENNReal.ofReal (‖z‖ ^ m / (Nat.factorial m : ℝ)) := by
              apply MeasureTheory.lintegral_mono
              intro s
              dsimp only
              rw [← ofReal_norm_eq_enorm]
              exact ENNReal.ofReal_le_ofReal (hf_norm_le m s)
          _ = ENNReal.ofReal (‖z‖ ^ m / (Nat.factorial m : ℝ)) *
                volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) := by
              rw [MeasureTheory.setLIntegral_const]
          _ = ENNReal.ofReal (2 * Real.pi * (‖z‖ ^ m / (Nat.factorial m : ℝ))) := by
              rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity), mul_comm]
      have htsum_le :
          (∑' m : ℕ, ∫⁻ s in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f m s‖ₑ) ≤
            ∑' m : ℕ, ENNReal.ofReal (2 * Real.pi * (‖z‖ ^ m / (Nat.factorial m : ℝ))) :=
        ENNReal.tsum_le_tsum hterm
      have hfin : (∑' m : ℕ, ENNReal.ofReal (2 * Real.pi * (‖z‖ ^ m / (Nat.factorial m : ℝ)))) < ⊤ := by
        have hsum_r : Summable (fun m : ℕ => 2 * Real.pi * (‖z‖ ^ m / (Nat.factorial m : ℝ))) :=
          (NormedSpace.expSeries_div_hasSum_exp ℝ ‖z‖).summable.mul_left (2 * Real.pi)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsum_r]
        exact ENNReal.ofReal_lt_top
      exact ne_top_of_le_ne_top (ne_of_lt hfin) htsum_le
    exact MeasureTheory.integral_tsum hmeas hlintegral
  simp_rw [hpt]
  rw [hswap, ← tsum_mul_left]
  have heval_term : ∀ m : ℕ,
      (1 / (2 * Real.pi : ℂ)) * ∫ s in (0 : ℝ)..(2 * Real.pi), f m s =
      if n ≤ m ∧ (m - n) % 2 = 0 then
        ((-1 : ℂ) ^ ((m - n) / 2) /
          ((Nat.factorial ((m - n) / 2) : ℂ) * (Nat.factorial (n + (m - n) / 2) : ℂ))) *
          (z / 2) ^ m
      else 0 := fun m => fourier_sin_pow m n z
  simp_rw [heval_term]
  unfold besselJNat
  symm
  refine tsum_eq_tsum_of_ne_zero_bij (fun k => n + 2 * k.1) ?_ ?_ ?_
  · intro a b hab
    dsimp only at hab
    exact Subtype.ext (by omega)
  · intro m hm
    rw [Function.mem_support] at hm
    split_ifs at hm with h
    · refine ⟨⟨(m - n) / 2, ?_⟩, by dsimp; omega⟩
      rw [Function.mem_support]
      have hm_eq : n + 2 * ((m - n) / 2) = m := by omega
      simpa [hm_eq] using hm
    · exact absurd rfl hm
  · intro k
    have hcond : n ≤ n + 2 * k.1 ∧ (n + 2 * k.1 - n) % 2 = 0 := ⟨by omega, by omega⟩
    rw [if_pos hcond]
    have hdiv : (n + 2 * k.1 - n) / 2 = k.1 := by omega
    rw [hdiv]

private lemma factorial_add_ge_mul_pow (n k : ℕ) :
    (Nat.factorial n : ℝ) * ((n + 1 : ℝ) ^ k) ≤ (Nat.factorial (n + k) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsucc : n + (k + 1) = (n + k) + 1 := by omega
    rw [hsucc, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hle : (n + 1 : ℝ) ≤ ((n + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + k + 1)
    calc (Nat.factorial n : ℝ) * ((n + 1 : ℝ) ^ k * (n + 1 : ℝ))
        = (n + 1 : ℝ) * ((Nat.factorial n : ℝ) * (n + 1 : ℝ) ^ k) := by ring
      _ ≤ ((n + k + 1 : ℕ) : ℝ) * (Nat.factorial (n + k) : ℝ) := by
          gcongr

private lemma factorial_succ_ge_two_pow (m : ℕ) :
    (2 : ℝ) ^ m ≤ (Nat.factorial (m + 1) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    have h2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
    gcongr

/-- **Non-vanishing of `besselJNat n (2α)` for all `n ≥ 2 α²` (`α ≠ 0`):**
    Factoring out the leading term `α^n / n!`, the tail sum is bounded strictly by
    `(2 / 3) * |α|^n / n! < |α|^n / n!`. -/
theorem besselJNat_ne_zero_of_large (α : ℝ) (hα : α ≠ 0) (n : ℕ) (hn : 2 * α ^ 2 ≤ (n : ℝ)) :
    besselJNat n (2 * α : ℂ) ≠ 0 := by
  unfold besselJNat
  let t : ℕ → ℂ := fun k =>
    ((-1 : ℂ) ^ k / ((Nat.factorial k : ℂ) * (Nat.factorial (n + k) : ℂ))) *
      ((2 * (α : ℂ)) / 2) ^ (n + 2 * k)
  have ht_simp : ∀ k : ℕ,
      t k = ((-1 : ℂ) ^ k / ((Nat.factorial k : ℂ) * (Nat.factorial (n + k) : ℂ))) *
        (α : ℂ) ^ (n + 2 * k) := by
    intro k; dsimp only [t]; congr 2; ring
  have ht0 : ‖t 0‖ = |α| ^ n / (Nat.factorial n : ℝ) := by
    rw [ht_simp 0]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, add_zero, one_mul, mul_zero,
      norm_mul, norm_div, norm_one, Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    ring
  have ht0_pos : 0 < ‖t 0‖ := by
    rw [ht0]
    have hα_pos : 0 < |α| := abs_pos.mpr hα
    positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hratio : α ^ 2 / ((n : ℝ) + 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn1_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have htail_bound : ∀ m : ℕ, ‖t (m + 1)‖ ≤ ‖t 0‖ * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ m) := by
    intro m
    rw [ht_simp (m + 1), ht0, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
        norm_mul, Complex.norm_natCast, Complex.norm_natCast, norm_pow,
        Complex.norm_real, Real.norm_eq_abs]
    have hpow_split : |α| ^ (n + 2 * (m + 1)) = |α| ^ n * (α ^ 2) ^ (m + 1) := by
      rw [pow_add, pow_mul, sq_abs]
    rw [hpow_split]
    have hfac1 : (2 : ℝ) ^ m ≤ (Nat.factorial (m + 1) : ℝ) := factorial_succ_ge_two_pow m
    have hfac2 : (Nat.factorial n : ℝ) * ((n + 1 : ℝ) ^ (m + 1)) ≤ (Nat.factorial (n + (m + 1)) : ℝ) :=
      factorial_add_ge_mul_pow n (m + 1)
    have hprod_ge : (2 : ℝ) ^ m * ((Nat.factorial n : ℝ) * ((n + 1 : ℝ) ^ (m + 1))) ≤
        (Nat.factorial (m + 1) : ℝ) * (Nat.factorial (n + (m + 1)) : ℝ) := by gcongr
    have hpos_den : 0 < (2 : ℝ) ^ m * ((Nat.factorial n : ℝ) * ((n + 1 : ℝ) ^ (m + 1))) := by positivity
    have hfn_ne : (Nat.factorial n : ℝ) ≠ 0 := by positivity
    calc 1 / ((Nat.factorial (m + 1) : ℝ) * (Nat.factorial (n + (m + 1)) : ℝ)) *
          (|α| ^ n * (α ^ 2) ^ (m + 1))
        ≤ 1 / ((2 : ℝ) ^ m * ((Nat.factorial n : ℝ) * ((n + 1 : ℝ) ^ (m + 1)))) *
          (|α| ^ n * (α ^ 2) ^ (m + 1)) := by gcongr
      _ = (|α| ^ n / (Nat.factorial n : ℝ)) *
          ((α ^ 2 / ((n : ℝ) + 1)) ^ (m + 1) / (2 : ℝ) ^ m) := by
            rw [div_pow]; field_simp [hfn_ne]; ring
      _ ≤ (|α| ^ n / (Nat.factorial n : ℝ)) * ((1 / 2 : ℝ) ^ (m + 1) / (2 : ℝ) ^ m) := by
            gcongr
      _ = (|α| ^ n / (Nat.factorial n : ℝ)) * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ m) := by
            rw [pow_succ', div_pow, one_pow]
            have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
              rw [← mul_pow]; norm_num
            rw [div_pow, one_pow, h4]
            field_simp [hfn_ne]
            ring
  have hgeom_sum : Summable (fun m : ℕ => ‖t 0‖ * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ m)) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left _).mul_left _
  have ht_succ_sum : Summable (fun m : ℕ => t (m + 1)) :=
    Summable.of_norm_bounded hgeom_sum htail_bound
  have ht_sum : Summable t := (summable_nat_add_iff 1).mp ht_succ_sum
  have htail_le : ‖∑' m : ℕ, t (m + 1)‖ ≤ (2 / 3 : ℝ) * ‖t 0‖ := by
    have hgeom_val : (∑' m : ℕ, (1 / 4 : ℝ) ^ m) = 4 / 3 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    calc ‖∑' m : ℕ, t (m + 1)‖
        ≤ ∑' m : ℕ, ‖t (m + 1)‖ := norm_tsum_le_tsum_norm ht_succ_sum.norm
      _ ≤ ∑' m : ℕ, ‖t 0‖ * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ m) :=
          Summable.tsum_le_tsum htail_bound ht_succ_sum.norm hgeom_sum
      _ = ‖t 0‖ * ((1 / 2 : ℝ) * ∑' m : ℕ, (1 / 4 : ℝ) ^ m) := by
          rw [tsum_mul_left, tsum_mul_left]
      _ = (2 / 3 : ℝ) * ‖t 0‖ := by rw [hgeom_val]; ring
  intro hzero
  have hsplit : ∑' k : ℕ, t k = t 0 + ∑' m : ℕ, t (m + 1) := ht_sum.tsum_eq_zero_add
  have htsum_eq : ∑' k : ℕ, t k = 0 := by
    simpa [t] using hzero
  rw [htsum_eq] at hsplit
  have hneg : t 0 = -(∑' m : ℕ, t (m + 1)) := eq_neg_of_add_eq_zero_left hsplit.symm
  have hnorm_eq : ‖t 0‖ = ‖∑' m : ℕ, t (m + 1)‖ := by rw [hneg, norm_neg]
  linarith

/-- **Theorem 6 (Part 2 — Infinite Fourier Support):**
    For every `α ≠ 0`, infinitely many Fourier modes `n : ℕ` of
    `exp(2 i α sin s)` are nonzero (specifically every `n ≥ 2 α²`). -/
theorem theorem6_infinite_spectral_genus (α : ℝ) (hα : α ≠ 0) :
    Set.Infinite { n : ℕ |
      (1 / (2 * Real.pi : ℂ)) *
        ∫ s in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((2 * α : ℂ) * (Real.sin s : ℂ) - (n : ℂ) * (s : ℂ))) ≠ 0 } := by
  let N : ℕ := Nat.ceil (2 * α ^ 2)
  refine (Set.Ici_infinite N).mono ?_
  intro n hn
  rw [Set.mem_setOf_eq, ← besselJNat_eq_fourier_coeff n (2 * α : ℂ)]
  have hle : 2 * α ^ 2 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Set.mem_Ici.mp hn))
  exact besselJNat_ne_zero_of_large α hα n hle

/-- Semantic alias for `theorem6_infinite_spectral_genus`: makes explicit that the Lean
    statement formalizes infinite Fourier support of `exp (2 i α sin s)` (every mode
    `n ≥ 2 α²` is nonzero), while the unconditional exclusion of finite-gap spectral genus
    `g ≥ 2` via Its–Kotlyarov and Nevanlinna order remains in the analytic layer. -/
theorem theorem6_infinite_fourier_support (α : ℝ) (hα : α ≠ 0) :
    Set.Infinite { n : ℕ |
      (1 / (2 * Real.pi : ℂ)) *
        ∫ s in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((2 * α : ℂ) * (Real.sin s : ℂ) - (n : ℂ) * (s : ℂ))) ≠ 0 } :=
  theorem6_infinite_spectral_genus α hα


end DG26.ProofTheorem6Residual
