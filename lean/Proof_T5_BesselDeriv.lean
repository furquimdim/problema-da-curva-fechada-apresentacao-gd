import TheoremStatements
import Proof_T4_Axis
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Proof of Theorem 5: Parametric Bessel `J_0` Second-Derivative Identity (DG-26)

Proves:
`theorem5_bessel_second_deriv`: for all `α : ℂ`,
```
iteratedDeriv 2 (fun κ₀ : ℂ => floquetTrace κ₀ α) 0 =
  -2 * (Real.pi : ℂ) ^ 2 * (besselJ0 (2 * α)) ^ 2
```
Directly targets the immutable `TheoremStatements.lean` (`Statements/`) with zero `sorry`, zero `admit`,
zero custom `axiom`, zero `grind`, and zero `native_decide`.
-/

namespace DG26.ProofT5BesselDeriv

open DG26.TheoremStatements
open DG26.ProofT4Axis
open MeasureTheory

private lemma norm_cI_le (α : ℂ) (m : ℕ) :
    ‖cI α m‖ ≤ Real.exp (Real.exp (2 * ‖α‖) * Real.pi) := by
  let M : ℝ := Real.exp (2 * ‖α‖)
  have hM : 0 ≤ M := Real.exp_nonneg _
  have hPb : ∀ t ∈ Set.Icc 0 (2 * Real.pi), ‖eCurv α t‖ ≤ M := fun t _ => norm_eCurv_le α t
  have hMb : ∀ t ∈ Set.Icc 0 (2 * Real.pi), ‖eCurv (-α) t‖ ≤ M := fun t _ => by
    simpa [norm_neg] using norm_eCurv_le (-α) t
  have hs : (2 * Real.pi : ℝ) ∈ Set.Icc 0 (2 * Real.pi) :=
    ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hb := (holoChen_norm_bound (eCurv α) (eCurv (-α)) M hM hPb hMb m (2 * Real.pi) hs).1
  have hsimp : M * (2 * Real.pi) / 2 = M * Real.pi := by ring
  rw [hsimp] at hb
  have hhasSum : HasSum (fun n : ℕ => (M * Real.pi) ^ n / (Nat.factorial n : ℝ))
      (Real.exp (M * Real.pi)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ (M * Real.pi)
  have hterm : (M * Real.pi) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) ≤
      Real.exp (M * Real.pi) := by
    refine le_hasSum hhasSum (2 * m) ?_
    intro k _
    positivity
  exact le_trans hb hterm

private lemma norm_traceCoeff_le (α : ℂ) (n : ℕ) :
    ‖traceCoeff α n‖ ≤ 2 * Real.exp (Real.exp (2 * ‖α‖) * Real.pi) := by
  unfold traceCoeff
  split_ifs
  · calc ‖cI α (n / 2) + cI (-α) (n / 2)‖
        ≤ ‖cI α (n / 2)‖ + ‖cI (-α) (n / 2)‖ := norm_add_le _ _
      _ ≤ Real.exp (Real.exp (2 * ‖α‖) * Real.pi) +
            Real.exp (Real.exp (2 * ‖α‖) * Real.pi) := by
          gcongr
          · exact norm_cI_le α (n / 2)
          · simpa [norm_neg] using norm_cI_le (-α) (n / 2)
      _ = 2 * Real.exp (Real.exp (2 * ‖α‖) * Real.pi) := by ring
  · rw [norm_zero]
    positivity

private lemma hasFPowerSeriesOnBall_floquetTrace (α : ℂ) :
    HasFPowerSeriesOnBall (fun κ₀ : ℂ => floquetTrace κ₀ α)
      (FormalMultilinearSeries.ofScalars ℂ (traceCoeff α)) 0 1 where
  r_le := by
    refine FormalMultilinearSeries.le_radius_of_bound _
      (2 * Real.exp (Real.exp (2 * ‖α‖) * Real.pi)) ?_
    intro n
    rw [FormalMultilinearSeries.ofScalars_norm]
    simpa using norm_traceCoeff_le α n
  r_pos := zero_lt_one
  hasSum := by
    intro y _
    rw [zero_add]
    refine (hasSum_floquetTrace α y).congr_fun ?_
    intro n
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

private lemma iteratedDeriv_two_floquetTrace (α : ℂ) :
    iteratedDeriv 2 (fun κ₀ : ℂ => floquetTrace κ₀ α) 0 =
      2 * (cI α 1 + cI (-α) 1) := by
  have hpr := hasFPowerSeriesOnBall_floquetTrace α
  have hfact := hpr.factorial_smul (n := 2) (1 : ℂ)
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hfact
  rw [FormalMultilinearSeries.ofScalars_apply_eq] at hfact
  simp only [Nat.factorial, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul] at hfact
  rw [← hfact]
  simp [traceCoeff]

private lemma integral_eCurv_neg (α : ℂ) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), eCurv (-α) s =
      ∫ s in (0 : ℝ)..(2 * Real.pi), eCurv α s := by
  have hcomp := intervalIntegral.integral_comp_sub_left (eCurv α) (2 * Real.pi)
    (a := (0 : ℝ)) (b := 2 * Real.pi)
  have hsub1 : 2 * Real.pi - 2 * Real.pi = 0 := sub_self _
  have hsub2 : 2 * Real.pi - 0 = 2 * Real.pi := sub_zero _
  rw [hsub1, hsub2] at hcomp
  rw [← hcomp]
  congr! 2 with s
  simp only [eCurv, twoParamBishopCurvature, one_mul, Real.sin_two_pi_sub]
  push_cast
  congr 1
  ring

private lemma integral_eCurv_eq_besselJ0 (α : ℂ) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), eCurv α s =
      (2 * Real.pi : ℂ) * besselJ0 (2 * α) := by
  unfold besselJ0
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  rw [← mul_assoc, mul_one_div_cancel hpi, one_mul]
  congr! 2 with s
  simp only [eCurv, twoParamBishopCurvature, one_mul]
  congr 1
  ring

private lemma cI_one_add_neg (α : ℂ) :
    cI α 1 + cI (-α) 1 =
      -(1 / 4 : ℂ) *
        ((∫ s in (0 : ℝ)..(2 * Real.pi), eCurv α s) *
          (∫ s in (0 : ℝ)..(2 * Real.pi), eCurv (-α) s)) := by
  let F : ℝ → ℂ := fun t => ∫ u in (0 : ℝ)..t, eCurv α u
  let G : ℝ → ℂ := fun t => ∫ u in (0 : ℝ)..t, eCurv (-α) u
  have hcI1 : cI α 1 = -(1 / 4 : ℂ) * ∫ t in (0 : ℝ)..(2 * Real.pi), G t * eCurv α t := by
    have hdef : cI α 1 = -(1 / 2 : ℂ) *
        ∫ t in (0 : ℝ)..(2 * Real.pi), eCurv α t * ((1 / 2 : ℂ) * G t) := rfl
    rw [hdef]
    have hfun : (fun t : ℝ => eCurv α t * ((1 / 2 : ℂ) * G t)) =
        fun t : ℝ => (1 / 2 : ℂ) * (G t * eCurv α t) := by
      ext t; ring
    rw [hfun, intervalIntegral.integral_const_mul]
    ring
  have hcI2 : cI (-α) 1 = -(1 / 4 : ℂ) * ∫ t in (0 : ℝ)..(2 * Real.pi), eCurv (-α) t * F t := by
    have hdef : cI (-α) 1 = -(1 / 2 : ℂ) *
        ∫ t in (0 : ℝ)..(2 * Real.pi), eCurv (-α) t * ((1 / 2 : ℂ) * F t) := by
      simp [cI, holoChenI, holoChenPair, F]
    rw [hdef]
    have hfun : (fun t : ℝ => eCurv (-α) t * ((1 / 2 : ℂ) * F t)) =
        fun t : ℝ => (1 / 2 : ℂ) * (eCurv (-α) t * F t) := by
      ext t; ring
    rw [hfun, intervalIntegral.integral_const_mul]
    ring
  have hFderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F (eCurv α x) x := by
    intro x _
    exact intervalIntegral.integral_hasDerivAt_right
      ((continuous_eCurv α).intervalIntegrable 0 x)
      ((continuous_eCurv α).stronglyMeasurableAtFilter volume (nhds x))
      (continuous_eCurv α).continuousAt
  have hGderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt G (eCurv (-α) x) x := by
    intro x _
    exact intervalIntegral.integral_hasDerivAt_right
      ((continuous_eCurv (-α)).intervalIntegrable 0 x)
      ((continuous_eCurv (-α)).stronglyMeasurableAtFilter volume (nhds x))
      (continuous_eCurv (-α)).continuousAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hGderiv hFderiv
    ((continuous_eCurv (-α)).intervalIntegrable 0 (2 * Real.pi))
    ((continuous_eCurv α).intervalIntegrable 0 (2 * Real.pi))
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  rw [hF0, hG0, mul_zero, sub_zero] at hibp
  rw [hcI1, hcI2, hibp]
  dsimp only [F, G]
  ring

/-- **Theorem 5 (Part 1, Bessel `J_0` Second-Derivative Identity):**
    For all `α : ℂ`, the second complex derivative of the entire Floquet discriminant
    `Δ(κ₀, α)` with respect to `κ₀` at `κ₀ = 0` satisfies
    `∂²Δ/∂κ₀²|_{κ₀=0} = -2 π² J_0(2 α)²`. -/
theorem theorem5_bessel_second_deriv (α : ℂ) :
    iteratedDeriv 2 (fun κ₀ : ℂ => floquetTrace κ₀ α) 0 =
      -2 * (Real.pi : ℂ) ^ 2 * (besselJ0 (2 * α)) ^ 2 := by
  rw [iteratedDeriv_two_floquetTrace, cI_one_add_neg, integral_eCurv_neg,
    integral_eCurv_eq_besselJ0]
  ring


end DG26.ProofT5BesselDeriv
