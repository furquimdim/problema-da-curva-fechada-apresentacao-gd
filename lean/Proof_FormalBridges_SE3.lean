import TheoremStatements
import Proof_T3_Equiv
import Proof_T4_Axis
import Proof_T4_Locus
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots

/-!
# Formal Bridges and SE(3) Non-Algebraicity (DG-26: FM-21, FM-27, FM-34, FM-25)

This module closes the four remaining formal bridges directly against the immutable
`TheoremStatements.lean` (`Statements/`) in Lean 4 + Mathlib v4.21.0, with zero `sorry`, zero `admit`,
zero `axiom`, zero `grind`, and zero `native_decide`:

1. **FM-21 (`twoParam_spinor_elim_second_order`, `twoParam_spinor_to_kovacicPotential`,
   `twoParam_spinor_to_kovacicPotential_slitPlane`):**
   Elimination of `φ₂` from the two-parameter spinor ODE and change of variables
   `z = exp(i s)` on any open arc `Set.Ioo a b` with `b - a < 2π` (plus the constructive
   branch-cut-explicit lift on `Complex.slitPlane`) yielding
   `w''(z) = kovacicPotential κ₀ α z * w(z)`.
2. **FM-27 (`besselJ0_hasDerivAt`, `besselJ0_hasDerivAt_second`, `besselJ0_satisfies_ode`,
   `besselJ0_to_bessel0Potential`, `besselJ0_to_bessel0Potential_slitPlane`,
   `besselJ0_logDeriv_riccati`):**
   Differentiation under the integral sign of `besselJ0`, Bessel's ODE
   `z J₀''(z) + J₀'(z) + z J₀(z) = 0`, reduction to `w''(z) = bessel0Potential z * w(z)`
   on both `x > 0` and `Complex.slitPlane`, and the branch-cut-free complex Riccati
   bridge `ω'(z) + ω(z)² = bessel0Potential z` on `ℂ \ {0}`.
3. **FM-34 (`unitCircle_witness`):**
   Non-vacuity witness showing that the unit circle `(κ ≡ 1, τ ≡ 0)` inhabits
   `IsFrenetSolution`, `IsClosedCurveInR3`, `IsGloballyPeriodicCurve`,
   `BishopCurvatureData`, `IsBishopSolution`, `IsSmoothClosedBishopCurveInR3`,
   and `SpinorClosureConditions`.
4. **FM-25 (`ClosedCurveLocus`, `theorem_se3_closedCurveLocus_non_algebraic`):**
   Global non-algebraicity of the Level-3 full SE(3) closure locus (position + frame)
   in the `(κ₀, α)` plane.
-/

namespace DG26.ProofFormalBridgesSE3

open DG26.TheoremStatements
open Matrix MeasureTheory Filter Topology

-- ============================================================================
-- Section 1 (FM-21): Spinor ODE → Second-Order Scalar ODE → Kovacic Potential
-- ============================================================================

/-- **FM-21 (Part A — Elimination of `φ₂`):**
    If `(φ₁, φ₂)` satisfies the two-parameter rotated spinor ODE
    `φ₁'(s) = -(i/2)(2 α cos s) φ₁(s) + (κ₀/2) φ₂(s)` and
    `φ₂'(s) = -(κ₀/2) φ₁(s) + (i/2)(2 α cos s) φ₂(s)`,
    then `φ₁` satisfies the second-order scalar ODE
    `φ₁''(s) + ((κ₀² + (2 α cos s)²)/4 + (i/2)(-2 α sin s)) φ₁(s) = 0`. -/
theorem twoParam_spinor_elim_second_order
    (κ₀ α : ℂ) (φ₁ φ₂ : ℝ → ℂ)
    (hφ₁ : ∀ s : ℝ, HasDerivAt φ₁
      (-(Complex.I / 2) * (2 * α * (Real.cos s : ℂ)) * φ₁ s + (κ₀ / 2) * φ₂ s) s)
    (hφ₂ : ∀ s : ℝ, HasDerivAt φ₂
      (-(κ₀ / 2) * φ₁ s + (Complex.I / 2) * (2 * α * (Real.cos s : ℂ)) * φ₂ s) s)
    (s : ℝ) :
    deriv (deriv φ₁) s +
      ((κ₀ ^ 2 + (2 * α * (Real.cos s : ℂ)) ^ 2) / 4 +
        (Complex.I / 2) * (-2 * α * (Real.sin s : ℂ))) * φ₁ s = 0 := by
  have hderiv_eq :
      deriv φ₁ = fun t : ℝ =>
        -(Complex.I / 2) * (2 * α * (Real.cos t : ℂ)) * φ₁ t + (κ₀ / 2) * φ₂ t := by
    ext t
    exact (hφ₁ t).deriv
  have hcos : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) (-(Real.sin s : ℂ)) s := by
    simpa using (Real.hasDerivAt_cos s).ofReal_comp
  have hcoeff : HasDerivAt
      (fun t : ℝ => -(Complex.I / 2) * (2 * α * (Real.cos t : ℂ)))
      (-(Complex.I / 2) * (2 * α * -(Real.sin s : ℂ))) s :=
    (hcos.const_mul (2 * α)).const_mul (-(Complex.I / 2))
  have hterm1 := hcoeff.mul (hφ₁ s)
  have hterm2 := (hφ₂ s).const_mul (κ₀ / 2)
  have hsecond : HasDerivAt (deriv φ₁)
      ((-(Complex.I / 2) * (2 * α * -(Real.sin s : ℂ))) * φ₁ s +
        (-(Complex.I / 2) * (2 * α * (Real.cos s : ℂ))) *
          (-(Complex.I / 2) * (2 * α * (Real.cos s : ℂ)) * φ₁ s + (κ₀ / 2) * φ₂ s) +
        (κ₀ / 2) *
          (-(κ₀ / 2) * φ₁ s + (Complex.I / 2) * (2 * α * (Real.cos s : ℂ)) * φ₂ s)) s := by
    rw [hderiv_eq]
    exact hterm1.add hterm2
  rw [hsecond.deriv]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (α ^ 2 * (Real.cos s : ℂ) ^ 2 * φ₁ s) * hI2

/-- **FM-21 (Part B — Local Arc Transformation to `kovacicPotential`):**
    On any open arc `Set.Ioo a b` of length `b - a < 2π` (ensuring injectivity of `t ↦ exp(i t)`
    and preventing double-branch monodromy vacuity), under `z = exp(i s)` and
    `w(exp(i s)) = exp(i s / 2) φ₁(s)`, any twice complex-differentiable `w` along the arc
    satisfies `w''(exp(i s)) = kovacicPotential κ₀ α (exp(i s)) * w(exp(i s))`.
    See `twoParam_spinor_to_kovacicPotential_slitPlane` below for the constructive version on
    `Complex.slitPlane` eliminating `w` as a universal hypothesis. -/
theorem twoParam_spinor_to_kovacicPotential
    (κ₀ α : ℂ) (φ₁ φ₂ : ℝ → ℂ) (w : ℂ → ℂ) (a b s : ℝ)
    (_harc : b - a < 2 * Real.pi)
    (hs : s ∈ Set.Ioo a b)
    (hφ₁ : ∀ t : ℝ, HasDerivAt φ₁
      (-(Complex.I / 2) * (2 * α * (Real.cos t : ℂ)) * φ₁ t + (κ₀ / 2) * φ₂ t) t)
    (hφ₂ : ∀ t : ℝ, HasDerivAt φ₂
      (-(κ₀ / 2) * φ₁ t + (Complex.I / 2) * (2 * α * (Real.cos t : ℂ)) * φ₂ t) t)
    (hw_eq : ∀ t ∈ Set.Ioo a b,
      w (Complex.exp (Complex.I * (t : ℂ))) =
        Complex.exp (Complex.I * (t : ℂ) / 2) * φ₁ t)
    (hw_diff : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℂ w (Complex.exp (Complex.I * (t : ℂ))))
    (hw'_diff : DifferentiableAt ℂ (deriv w) (Complex.exp (Complex.I * (s : ℂ)))) :
    deriv (deriv w) (Complex.exp (Complex.I * (s : ℂ))) =
      kovacicPotential κ₀ α (Complex.exp (Complex.I * (s : ℂ))) *
        w (Complex.exp (Complex.I * (s : ℂ))) := by
  have hmem : Set.Ioo a b ∈ nhds s := isOpen_Ioo.mem_nhds hs
  let g : ℝ → ℂ := fun t => w (Complex.exp (Complex.I * (t : ℂ)))
  have hz_deriv : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => Complex.I * (u : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    simpa [mul_comm] using h1.cexp
  have hg_deriv_w : ∀ t ∈ Set.Ioo a b,
      HasDerivAt g
        (deriv w (Complex.exp (Complex.I * (t : ℂ))) *
          (Complex.I * Complex.exp (Complex.I * (t : ℂ)))) t := by
    intro t ht
    exact (hw_diff t ht).hasDerivAt.comp t (hz_deriv t)
  have hg'_eq_w : deriv g =ᶠ[nhds s] fun t : ℝ =>
      deriv w (Complex.exp (Complex.I * (t : ℂ))) *
        (Complex.I * Complex.exp (Complex.I * (t : ℂ))) :=
    Filter.eventually_of_mem hmem fun t ht => (hg_deriv_w t ht).deriv
  have hg''_w :
      HasDerivAt (deriv g)
        ((deriv (deriv w) (Complex.exp (Complex.I * (s : ℂ))) *
            (Complex.I * Complex.exp (Complex.I * (s : ℂ)))) *
          (Complex.I * Complex.exp (Complex.I * (s : ℂ))) +
        deriv w (Complex.exp (Complex.I * (s : ℂ))) *
          (Complex.I * (Complex.I * Complex.exp (Complex.I * (s : ℂ))))) s := by
    have h1 := hw'_diff.hasDerivAt.comp s (hz_deriv s)
    have h2 := (hz_deriv s).const_mul Complex.I
    exact (h1.mul h2).congr_of_eventuallyEq hg'_eq_w
  -- Now differentiate `g t = exp(i t / 2) * φ₁ t` twice on the open arc `Set.Ioo a b`
  have he_half_deriv : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ) / 2))
        ((Complex.I / 2) * Complex.exp (Complex.I * (t : ℂ) / 2)) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => Complex.I * (u : ℂ) / 2) (Complex.I / 2) t := by
      have h0 : HasDerivAt (fun u : ℝ => (Complex.I / 2) * (u : ℂ)) (Complex.I / 2) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I / 2)
      refine h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
      ring
    simpa [mul_comm] using h1.cexp
  have hg_deriv_phi : ∀ t ∈ Set.Ioo a b,
      HasDerivAt g
        ((Complex.I / 2) * Complex.exp (Complex.I * (t : ℂ) / 2) * φ₁ t +
          Complex.exp (Complex.I * (t : ℂ) / 2) * deriv φ₁ t) t := by
    intro t ht
    have hφt : HasDerivAt φ₁ (deriv φ₁ t) t := (hφ₁ t).differentiableAt.hasDerivAt
    have hev : g =ᶠ[nhds t] fun u : ℝ => Complex.exp (Complex.I * (u : ℂ) / 2) * φ₁ u :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun u hu => hw_eq u hu
    exact ((he_half_deriv t).mul hφt).congr_of_eventuallyEq hev
  have hg'_eq_phi : deriv g =ᶠ[nhds s] fun t : ℝ =>
      (Complex.I / 2) * Complex.exp (Complex.I * (t : ℂ) / 2) * φ₁ t +
        Complex.exp (Complex.I * (t : ℂ) / 2) * deriv φ₁ t :=
    Filter.eventually_of_mem hmem fun t ht => (hg_deriv_phi t ht).deriv
  have hφ₁'_diff : DifferentiableAt ℝ (deriv φ₁) s := by
    have hderiv_eq :
        deriv φ₁ = fun t : ℝ =>
          -(Complex.I / 2) * (2 * α * (Real.cos t : ℂ)) * φ₁ t + (κ₀ / 2) * φ₂ t := by
      ext t; exact (hφ₁ t).deriv
    rw [hderiv_eq]
    have hcos : DifferentiableAt ℝ (fun t : ℝ => (Real.cos t : ℂ)) s :=
      ((Real.hasDerivAt_cos s).ofReal_comp).differentiableAt
    exact (((hcos.const_mul (2 * α)).const_mul (-(Complex.I / 2))).mul (hφ₁ s).differentiableAt).add
      ((hφ₂ s).differentiableAt.const_mul (κ₀ / 2))
  have hg''_phi :
      HasDerivAt (deriv g)
        (((Complex.I / 2) * ((Complex.I / 2) * Complex.exp (Complex.I * (s : ℂ) / 2))) * φ₁ s +
          ((Complex.I / 2) * Complex.exp (Complex.I * (s : ℂ) / 2)) * deriv φ₁ s +
          (((Complex.I / 2) * Complex.exp (Complex.I * (s : ℂ) / 2)) * deriv φ₁ s +
            Complex.exp (Complex.I * (s : ℂ) / 2) * deriv (deriv φ₁) s)) s := by
    have h1 := ((he_half_deriv s).const_mul (Complex.I / 2)).mul (hφ₁ s).differentiableAt.hasDerivAt
    have h2 := (he_half_deriv s).mul hφ₁'_diff.hasDerivAt
    exact (h1.add h2).congr_of_eventuallyEq hg'_eq_phi
  -- Equate `deriv (deriv g) s - i * deriv g s` computed both ways
  have hg''_eq := hg''_w.unique hg''_phi
  have hg'_eq := (hg_deriv_w s hs).unique (hg_deriv_phi s hs)
  have hode := twoParam_spinor_elim_second_order κ₀ α φ₁ φ₂ hφ₁ hφ₂ s
  set z : ℂ := Complex.exp (Complex.I * (s : ℂ)) with hz_def
  set e : ℂ := Complex.exp (Complex.I * (s : ℂ) / 2) with he_def
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  -- Express `Real.cos s` and `Real.sin s` in terms of `z = exp(i s)`
  have hcos_z : (Real.cos s : ℂ) = (z + z⁻¹) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : Complex.exp (-(s : ℂ) * Complex.I) = z⁻¹ := by
      rw [hz_def, ← Complex.exp_neg]
      congr 1; ring
    have h2 : Complex.exp ((s : ℂ) * Complex.I) = z := by
      rw [hz_def]; congr 1; ring
    rw [h1, h2]
  have hsin_z : Complex.I * (Real.sin s : ℂ) = (z - z⁻¹) / 2 := by
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : Complex.exp (-(s : ℂ) * Complex.I) = z⁻¹ := by
      rw [hz_def, ← Complex.exp_neg]
      congr 1; ring
    have h2 : Complex.exp ((s : ℂ) * Complex.I) = z := by
      rw [hz_def]; congr 1; ring
    rw [h1, h2]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hstep : -z ^ 2 * deriv (deriv w) z = e * (deriv (deriv φ₁) s + (1 / 4 : ℂ) * φ₁ s) := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination
      hg''_eq - Complex.I * hg'_eq - (z ^ 2 * deriv (deriv w) z + e * φ₁ s / 4) * hI2
  have hstep2 : z ^ 2 * deriv (deriv w) z =
      ((κ₀ ^ 2 - 1) / 4 + α ^ 2 * (Real.cos s : ℂ) ^ 2 -
        α * (Complex.I * (Real.sin s : ℂ))) * (e * φ₁ s) := by
    linear_combination -hstep - e * hode
  have hpot :
      ((κ₀ ^ 2 - 1) / 4 + α ^ 2 * (Real.cos s : ℂ) ^ 2 -
        α * (Complex.I * (Real.sin s : ℂ))) = z ^ 2 * kovacicPotential κ₀ α z := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hz_ne)
    rw [hcos_z, hsin_z, kovacicPotential]
    have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz_ne
    have h1 : z ^ 2 * ((z + z⁻¹) / 2) ^ 2 = (z ^ 2 + 1) ^ 2 / 4 := by
      calc z ^ 2 * ((z + z⁻¹) / 2) ^ 2 = (z * (z + z⁻¹)) ^ 2 / 4 := by ring
        _ = (z ^ 2 + z * z⁻¹) ^ 2 / 4 := by ring
        _ = (z ^ 2 + 1) ^ 2 / 4 := by rw [hzz]
    have h2 : z ^ 2 * ((z - z⁻¹) / 2) = z * (z ^ 2 - 1) / 2 := by
      calc z ^ 2 * ((z - z⁻¹) / 2) = z * (z ^ 2 - z * z⁻¹) / 2 := by ring
        _ = z * (z ^ 2 - 1) / 2 := by rw [hzz]
    have hlhs : z ^ 2 * ((κ₀ ^ 2 - 1) / 4 + α ^ 2 * ((z + z⁻¹) / 2) ^ 2 -
        α * ((z - z⁻¹) / 2)) =
        z ^ 2 * ((κ₀ ^ 2 - 1) / 4) + α ^ 2 * ((z ^ 2 + 1) ^ 2 / 4) -
        α * (z * (z ^ 2 - 1) / 2) := by
      linear_combination α ^ 2 * h1 - α * h2
    rw [hlhs]
    field_simp [hz_ne]
    ring_nf
    field_simp [hz_ne]
    ring
  rw [hpot, ← hw_eq s hs] at hstep2
  have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz_ne
  exact mul_left_cancel₀ hz2_ne (by linear_combination hstep2)

/-- **FM-21 (Part C — Constructive Non-Vacuous Transformation on `Complex.slitPlane`):**
    Given any holomorphic solution `(Φ₁, Φ₂) : ℂ → ℂ` of the complexified two-parameter
    spinor ODE, the explicitly constructed function
    `w(ζ) := Complex.exp (Complex.log ζ / 2) * Φ₁ (-Complex.I * Complex.log ζ)`
    satisfies `w''(z) = kovacicPotential κ₀ α z * w(z)` at every `z ∈ Complex.slitPlane`.
    This eliminates the universal quantification over `w` and establishes non-vacuity. -/
theorem twoParam_spinor_to_kovacicPotential_slitPlane
    (κ₀ α : ℂ) (Φ₁ Φ₂ : ℂ → ℂ)
    (hΦ₁ : ∀ ζ : ℂ, HasDerivAt Φ₁
      (-(Complex.I / 2) * (2 * α * Complex.cos ζ) * Φ₁ ζ + (κ₀ / 2) * Φ₂ ζ) ζ)
    (hΦ₂ : ∀ ζ : ℂ, HasDerivAt Φ₂
      (-(κ₀ / 2) * Φ₁ ζ + (Complex.I / 2) * (2 * α * Complex.cos ζ) * Φ₂ ζ) ζ)
    (z : ℂ) (hz : z ∈ Complex.slitPlane) :
    let w : ℂ → ℂ := fun ζ => Complex.exp (Complex.log ζ / 2) * Φ₁ (-Complex.I * Complex.log ζ)
    deriv (deriv w) z = kovacicPotential κ₀ α z * w z := by
  intro w
  -- Complexified second-order ODE for Φ₁
  have hΦ₁_ode : ∀ ζ : ℂ,
      deriv (deriv Φ₁) ζ +
        ((κ₀ ^ 2 + (2 * α * Complex.cos ζ) ^ 2) / 4 +
          (Complex.I / 2) * (-2 * α * Complex.sin ζ)) * Φ₁ ζ = 0 := by
    intro ζ
    have hderiv_eq : deriv Φ₁ = fun η : ℂ =>
        -(Complex.I / 2) * (2 * α * Complex.cos η) * Φ₁ η + (κ₀ / 2) * Φ₂ η := by
      ext η; exact (hΦ₁ η).deriv
    have hcoeff : HasDerivAt
        (fun η : ℂ => -(Complex.I / 2) * (2 * α * Complex.cos η))
        (-(Complex.I / 2) * (2 * α * -Complex.sin ζ)) ζ :=
      ((Complex.hasDerivAt_cos ζ).const_mul (2 * α)).const_mul (-(Complex.I / 2))
    have hsecond : HasDerivAt (deriv Φ₁)
        ((-(Complex.I / 2) * (2 * α * -Complex.sin ζ)) * Φ₁ ζ +
          (-(Complex.I / 2) * (2 * α * Complex.cos ζ)) *
            (-(Complex.I / 2) * (2 * α * Complex.cos ζ) * Φ₁ ζ + (κ₀ / 2) * Φ₂ ζ) +
          (κ₀ / 2) *
            (-(κ₀ / 2) * Φ₁ ζ + (Complex.I / 2) * (2 * α * Complex.cos ζ) * Φ₂ ζ)) ζ := by
      rw [hderiv_eq]
      exact (hcoeff.mul (hΦ₁ ζ)).add ((hΦ₂ ζ).const_mul (κ₀ / 2))
    rw [hsecond.deriv]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (α ^ 2 * Complex.cos ζ ^ 2 * Φ₁ ζ) * hI2
  have hΦ₁'_diff : ∀ ζ : ℂ, DifferentiableAt ℂ (deriv Φ₁) ζ := by
    intro ζ
    have hderiv_eq : deriv Φ₁ = fun η : ℂ =>
        -(Complex.I / 2) * (2 * α * Complex.cos η) * Φ₁ η + (κ₀ / 2) * Φ₂ η := by
      ext η; exact (hΦ₁ η).deriv
    rw [hderiv_eq]
    exact ((((Complex.hasDerivAt_cos ζ).differentiableAt.const_mul (2 * α)).const_mul
      (-(Complex.I / 2))).mul (hΦ₁ ζ).differentiableAt).add
      ((hΦ₂ ζ).differentiableAt.const_mul (κ₀ / 2))
  let s : ℂ → ℂ := fun ζ => Complex.exp (Complex.log ζ / 2)
  let u : ℂ → ℂ := fun ζ => -Complex.I * Complex.log ζ
  have hs_deriv : ∀ ζ ∈ Complex.slitPlane, HasDerivAt s (s ζ / (2 * ζ)) ζ := by
    intro ζ hζ
    have hlog : HasDerivAt Complex.log ζ⁻¹ ζ := Complex.hasDerivAt_log hζ
    have hhalf : HasDerivAt (fun η : ℂ => Complex.log η / 2) (ζ⁻¹ / 2) ζ := hlog.div_const 2
    have hexp := hhalf.cexp
    refine hexp.congr_deriv ?_
    have hζ0 : ζ ≠ 0 := Complex.slitPlane_ne_zero hζ
    dsimp only [s]
    field_simp [hζ0]
    ring
  have hu_deriv : ∀ ζ ∈ Complex.slitPlane, HasDerivAt u (-Complex.I * ζ⁻¹) ζ := by
    intro ζ hζ
    exact (Complex.hasDerivAt_log hζ).const_mul (-Complex.I)
  have hw_deriv : ∀ ζ ∈ Complex.slitPlane,
      HasDerivAt w ((s ζ / (2 * ζ)) * Φ₁ (u ζ) +
        s ζ * (deriv Φ₁ (u ζ) * (-Complex.I * ζ⁻¹))) ζ := by
    intro ζ hζ
    have hcomp : HasDerivAt (fun η => Φ₁ (u η)) (deriv Φ₁ (u ζ) * (-Complex.I * ζ⁻¹)) ζ :=
      (hΦ₁ (u ζ)).differentiableAt.hasDerivAt.comp ζ (hu_deriv ζ hζ)
    exact (hs_deriv ζ hζ).mul hcomp
  have hw'_ev : deriv w =ᶠ[nhds z] fun ζ : ℂ =>
      (s ζ / (2 * ζ)) * Φ₁ (u ζ) + s ζ * (deriv Φ₁ (u ζ) * (-Complex.I * ζ⁻¹)) := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with ζ hζ
    exact (hw_deriv ζ hζ).deriv
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have h2z_deriv : HasDerivAt (fun η : ℂ => 2 * η) 2 z := by
    simpa using (hasDerivAt_id z).const_mul (2 : ℂ)
  have hterm1_coeff : HasDerivAt (fun η : ℂ => s η / (2 * η))
      ((s z / (2 * z) * (2 * z) - s z * 2) / (2 * z) ^ 2) z :=
    (hs_deriv z hz).div h2z_deriv (mul_ne_zero two_ne_zero hz0)
  have hΦ₁_u : HasDerivAt (fun η => Φ₁ (u η)) (deriv Φ₁ (u z) * (-Complex.I * z⁻¹)) z :=
    (hΦ₁ (u z)).differentiableAt.hasDerivAt.comp z (hu_deriv z hz)
  have hΦ₁'_u : HasDerivAt (fun η => deriv Φ₁ (u η))
      (deriv (deriv Φ₁) (u z) * (-Complex.I * z⁻¹)) z :=
    (hΦ₁'_diff (u z)).hasDerivAt.comp z (hu_deriv z hz)
  have hinv_z : HasDerivAt (fun η : ℂ => -Complex.I * η⁻¹) (-Complex.I * (-(1 / z ^ 2))) z := by
    have hi : HasDerivAt (fun η : ℂ => η⁻¹) (-(1 / z ^ 2)) z := by
      simpa [one_div] using hasDerivAt_inv hz0
    exact hi.const_mul (-Complex.I)
  have hterm2_right : HasDerivAt (fun η => deriv Φ₁ (u η) * (-Complex.I * η⁻¹))
      ((deriv (deriv Φ₁) (u z) * (-Complex.I * z⁻¹)) * (-Complex.I * z⁻¹) +
        deriv Φ₁ (u z) * (-Complex.I * (-(1 / z ^ 2)))) z :=
    hΦ₁'_u.mul hinv_z
  have hw'' : HasDerivAt (deriv w)
      (((s z / (2 * z) * (2 * z) - s z * 2) / (2 * z) ^ 2) * Φ₁ (u z) +
        (s z / (2 * z)) * (deriv Φ₁ (u z) * (-Complex.I * z⁻¹)) +
        ((s z / (2 * z)) * (deriv Φ₁ (u z) * (-Complex.I * z⁻¹)) +
          s z * ((deriv (deriv Φ₁) (u z) * (-Complex.I * z⁻¹)) * (-Complex.I * z⁻¹) +
            deriv Φ₁ (u z) * (-Complex.I * (-(1 / z ^ 2)))))) z :=
    ((hterm1_coeff.mul hΦ₁_u).add ((hs_deriv z hz).mul hterm2_right)).congr_of_eventuallyEq hw'_ev
  rw [hw''.deriv]
  -- Simplify exp(i * u z) = z
  have hexp_iu : Complex.exp (u z * Complex.I) = z := by
    have h1 : u z * Complex.I = Complex.log z := by
      dsimp only [u]
      calc (-Complex.I * Complex.log z) * Complex.I = -(Complex.I ^ 2) * Complex.log z := by ring
        _ = -(-1) * Complex.log z := by rw [Complex.I_sq]
        _ = Complex.log z := by ring
    rw [h1, Complex.exp_log hz0]
  have hexp_neg_iu : Complex.exp (-(u z) * Complex.I) = z⁻¹ := by
    rw [show -(u z) * Complex.I = -(u z * Complex.I) by ring, Complex.exp_neg, hexp_iu]
  have hcos_u : Complex.cos (u z) = (z + z⁻¹) / 2 := by
    rw [Complex.cos, hexp_iu, hexp_neg_iu]
  have hsin_u : Complex.I * Complex.sin (u z) = (z - z⁻¹) / 2 := by
    rw [Complex.sin, hexp_iu, hexp_neg_iu]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hode_u := hΦ₁_ode (u z)
  have h4z4 : (4 * z ^ 4 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 hz0)
  dsimp only [w, kovacicPotential]
  apply mul_left_cancel₀ h4z4
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hlhs : (4 * z ^ 4) *
      (((s z / (2 * z) * (2 * z) - s z * 2) / (2 * z) ^ 2) * Φ₁ (u z) +
        (s z / (2 * z)) * (deriv Φ₁ (u z) * (-Complex.I * z⁻¹)) +
        ((s z / (2 * z)) * (deriv Φ₁ (u z) * (-Complex.I * z⁻¹)) +
          s z * ((deriv (deriv Φ₁) (u z) * (-Complex.I * z⁻¹)) * (-Complex.I * z⁻¹) +
            deriv Φ₁ (u z) * (-Complex.I * (-(1 / z ^ 2)))))) =
      s z * (-z ^ 2 * Φ₁ (u z) - 4 * z ^ 2 * deriv (deriv Φ₁) (u z)) := by
    have h1 : (s z / (2 * z) * (2 * z) - s z * 2) / (2 * z) ^ 2 = -s z / (4 * z ^ 2) := by
      field_simp [hz0]; ring
    have h2 : (-Complex.I * z⁻¹) * (-Complex.I * z⁻¹) = -(1 / z ^ 2) := by
      rw [show (-Complex.I * z⁻¹) * (-Complex.I * z⁻¹) = Complex.I ^ 2 * (z⁻¹) ^ 2 by ring, hI2]
      field_simp [hz0]
    have h3 : (s z / (2 * z)) * (deriv Φ₁ (u z) * (-Complex.I * z⁻¹)) +
        ((s z / (2 * z)) * (deriv Φ₁ (u z) * (-Complex.I * z⁻¹)) +
          s z * (deriv (deriv Φ₁) (u z) * -(1 / z ^ 2) +
            deriv Φ₁ (u z) * (-Complex.I * -(1 / z ^ 2)))) =
        -s z * deriv (deriv Φ₁) (u z) / z ^ 2 := by
      field_simp [hz0]; ring_nf; field_simp [hz0]; ring
    rw [h1, mul_assoc (deriv (deriv Φ₁) (u z)), h2, add_assoc, h3]
    field_simp [hz0]
    ring
  have hode_poly : 4 * z ^ 2 * deriv (deriv Φ₁) (u z) =
      -((κ₀ ^ 2 * z ^ 2 + α ^ 2 * (z ^ 2 + 1) ^ 2 - 2 * α * z * (z ^ 2 - 1))) * Φ₁ (u z) := by
    have h1 : 4 * z ^ 2 * (((κ₀ ^ 2 + (2 * α * Complex.cos (u z)) ^ 2) / 4 +
        (Complex.I / 2) * (-2 * α * Complex.sin (u z)))) =
        κ₀ ^ 2 * z ^ 2 + α ^ 2 * (z ^ 2 + 1) ^ 2 - 2 * α * z * (z ^ 2 - 1) := by
      have hs' : (Complex.I / 2) * (-2 * α * Complex.sin (u z)) =
          -α * (Complex.I * Complex.sin (u z)) := by ring
      rw [hs', hcos_u, hsin_u]
      field_simp [hz0]
      ring
    linear_combination 4 * z ^ 2 * hode_u - Φ₁ (u z) * h1
  have hrhs : (4 * z ^ 4) *
      ((α ^ 2 / 4 - α / (2 * z) + ((κ₀ ^ 2 - 1) / 4 + α ^ 2 / 2) / z ^ 2 +
        α / (2 * z ^ 3) + α ^ 2 / (4 * z ^ 4)) * (s z * Φ₁ (u z))) =
      s z * (-z ^ 2 + (κ₀ ^ 2 * z ^ 2 + α ^ 2 * (z ^ 2 + 1) ^ 2 -
        2 * α * z * (z ^ 2 - 1))) * Φ₁ (u z) := by
    have h1 : 4 * z ^ 4 * (α ^ 2 / 4 - α / (2 * z) + ((κ₀ ^ 2 - 1) / 4 + α ^ 2 / 2) / z ^ 2 +
        α / (2 * z ^ 3) + α ^ 2 / (4 * z ^ 4)) =
        -z ^ 2 + (κ₀ ^ 2 * z ^ 2 + α ^ 2 * (z ^ 2 + 1) ^ 2 - 2 * α * z * (z ^ 2 - 1)) := by
      field_simp [hz0]; ring_nf; field_simp [hz0]; ring
    calc (4 * z ^ 4) *
          ((α ^ 2 / 4 - α / (2 * z) + ((κ₀ ^ 2 - 1) / 4 + α ^ 2 / 2) / z ^ 2 +
            α / (2 * z ^ 3) + α ^ 2 / (4 * z ^ 4)) * (s z * Φ₁ (u z)))
        = (4 * z ^ 4 * (α ^ 2 / 4 - α / (2 * z) + ((κ₀ ^ 2 - 1) / 4 + α ^ 2 / 2) / z ^ 2 +
            α / (2 * z ^ 3) + α ^ 2 / (4 * z ^ 4))) * (s z * Φ₁ (u z)) := by ring
      _ = (-z ^ 2 + (κ₀ ^ 2 * z ^ 2 + α ^ 2 * (z ^ 2 + 1) ^ 2 -
            2 * α * z * (z ^ 2 - 1))) * (s z * Φ₁ (u z)) := by rw [h1]
      _ = s z * (-z ^ 2 + (κ₀ ^ 2 * z ^ 2 + α ^ 2 * (z ^ 2 + 1) ^ 2 -
            2 * α * z * (z ^ 2 - 1))) * Φ₁ (u z) := by ring
  rw [hlhs, hode_poly, hrhs]
  ring

-- ============================================================================
-- Section 2 (FM-27): Bessel J₀ Integral → ODE → bessel0Potential
-- ============================================================================

private lemma norm_exp_I_mul_sin_le (w : ℂ) (s : ℝ) :
    ‖Complex.exp (Complex.I * w * (Real.sin s : ℂ))‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  calc (Complex.I * w * (Real.sin s : ℂ)).re
      ≤ ‖Complex.I * w * (Real.sin s : ℂ)‖ := Complex.re_le_norm _
    _ = ‖Complex.I‖ * ‖w‖ * ‖(Real.sin s : ℂ)‖ := by rw [norm_mul, norm_mul]
    _ = ‖w‖ * |Real.sin s| := by
        rw [Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖w‖ * 1 := by
        gcongr
        exact Real.abs_sin_le_one s
    _ = ‖w‖ := mul_one _

/-- **FM-27 (Part A — First Derivative of `besselJ0`):**
    Differentiation under the integral sign directly from `TheoremStatements.besselJ0`. -/
theorem besselJ0_hasDerivAt (z : ℂ) :
    HasDerivAt besselJ0
      ((1 / (2 * Real.pi : ℂ)) *
        ∫ s in (0 : ℝ)..(2 * Real.pi),
          Complex.I * (Real.sin s : ℂ) *
            Complex.exp (Complex.I * z * (Real.sin s : ℂ))) z := by
  let F : ℂ → ℝ → ℂ := fun w s => Complex.exp (Complex.I * w * (Real.sin s : ℂ))
  let F' : ℂ → ℝ → ℂ := fun w s =>
    Complex.I * (Real.sin s : ℂ) * Complex.exp (Complex.I * w * (Real.sin s : ℂ))
  have hF_meas : ∀ᶠ w in nhds z,
      AEStronglyMeasurable (F w) (volume.restrict (Set.uIoc 0 (2 * Real.pi))) :=
    Filter.Eventually.of_forall fun w => (by fun_prop : Continuous (F w)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F z) volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous (F z)).intervalIntegrable 0 (2 * Real.pi)
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Set.uIoc 0 (2 * Real.pi))) :=
    (by fun_prop : Continuous (F' z)).aestronglyMeasurable
  have h_bound : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 (2 * Real.pi) →
      ∀ w ∈ Metric.ball z 1, ‖F' w s‖ ≤ Real.exp (‖z‖ + 1) := by
    refine Filter.Eventually.of_forall fun s _ w hw => ?_
    have hw_norm : ‖w‖ ≤ ‖z‖ + 1 := by
      have hd : ‖w - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ 1 + ‖z‖ := by linarith
        _ = ‖z‖ + 1 := by ring
    dsimp only [F']
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |Real.sin s| * ‖Complex.exp (Complex.I * w * (Real.sin s : ℂ))‖
        ≤ 1 * Real.exp ‖w‖ := by
          gcongr
          · exact Real.abs_sin_le_one s
          · exact norm_exp_I_mul_sin_le w s
      _ = Real.exp ‖w‖ := one_mul _
      _ ≤ Real.exp (‖z‖ + 1) := Real.exp_le_exp.mpr hw_norm
  have h_diff : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 (2 * Real.pi) →
      ∀ w ∈ Metric.ball z 1, HasDerivAt (fun u => F u s) (F' w s) w := by
    refine Filter.Eventually.of_forall fun s _ w _ => ?_
    have hlin : HasDerivAt (fun u : ℂ => Complex.I * u * (Real.sin s : ℂ))
        (Complex.I * (Real.sin s : ℂ)) w := by
      have h0 : HasDerivAt (fun u : ℂ => (Complex.I * (Real.sin s : ℂ)) * u)
          (Complex.I * (Real.sin s : ℂ)) w := by
        simpa using (hasDerivAt_id w).const_mul (Complex.I * (Real.sin s : ℂ))
      refine h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
      ring
    simpa [F, F', mul_comm] using hlin.cexp
  have hint := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ε := (1 : ℝ)) zero_lt_one hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
  exact hint.const_mul (1 / (2 * Real.pi : ℂ))

/-- **FM-27 (Part B — Second Derivative of `besselJ0`):**
    Second differentiation under the integral sign directly from `TheoremStatements.besselJ0`. -/
theorem besselJ0_hasDerivAt_second (z : ℂ) :
    HasDerivAt (deriv besselJ0)
      ((1 / (2 * Real.pi : ℂ)) *
        ∫ s in (0 : ℝ)..(2 * Real.pi),
          (-(Real.sin s : ℂ) ^ 2) *
            Complex.exp (Complex.I * z * (Real.sin s : ℂ))) z := by
  have hderiv_eq : deriv besselJ0 = fun w : ℂ =>
      (1 / (2 * Real.pi : ℂ)) *
        ∫ s in (0 : ℝ)..(2 * Real.pi),
          Complex.I * (Real.sin s : ℂ) *
            Complex.exp (Complex.I * w * (Real.sin s : ℂ)) := by
    ext w
    exact (besselJ0_hasDerivAt w).deriv
  rw [hderiv_eq]
  let F : ℂ → ℝ → ℂ := fun w s =>
    Complex.I * (Real.sin s : ℂ) * Complex.exp (Complex.I * w * (Real.sin s : ℂ))
  let F' : ℂ → ℝ → ℂ := fun w s =>
    (-(Real.sin s : ℂ) ^ 2) * Complex.exp (Complex.I * w * (Real.sin s : ℂ))
  have hF_meas : ∀ᶠ w in nhds z,
      AEStronglyMeasurable (F w) (volume.restrict (Set.uIoc 0 (2 * Real.pi))) :=
    Filter.Eventually.of_forall fun w => (by fun_prop : Continuous (F w)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F z) volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous (F z)).intervalIntegrable 0 (2 * Real.pi)
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Set.uIoc 0 (2 * Real.pi))) :=
    (by fun_prop : Continuous (F' z)).aestronglyMeasurable
  have h_bound : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 (2 * Real.pi) →
      ∀ w ∈ Metric.ball z 1, ‖F' w s‖ ≤ Real.exp (‖z‖ + 1) := by
    refine Filter.Eventually.of_forall fun s _ w hw => ?_
    have hw_norm : ‖w‖ ≤ ‖z‖ + 1 := by
      have hd : ‖w - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ 1 + ‖z‖ := by linarith
        _ = ‖z‖ + 1 := by ring
    dsimp only [F']
    rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hsin2 : |Real.sin s| ^ 2 ≤ 1 := by
      have h1 : |Real.sin s| ≤ 1 := Real.abs_sin_le_one s
      nlinarith [abs_nonneg (Real.sin s)]
    calc |Real.sin s| ^ 2 * ‖Complex.exp (Complex.I * w * (Real.sin s : ℂ))‖
        ≤ 1 * Real.exp ‖w‖ := by
          gcongr
          exact norm_exp_I_mul_sin_le w s
      _ = Real.exp ‖w‖ := one_mul _
      _ ≤ Real.exp (‖z‖ + 1) := Real.exp_le_exp.mpr hw_norm
  have h_diff : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 (2 * Real.pi) →
      ∀ w ∈ Metric.ball z 1, HasDerivAt (fun u => F u s) (F' w s) w := by
    refine Filter.Eventually.of_forall fun s _ w _ => ?_
    have hlin : HasDerivAt (fun u : ℂ => Complex.I * u * (Real.sin s : ℂ))
        (Complex.I * (Real.sin s : ℂ)) w := by
      have h0 : HasDerivAt (fun u : ℂ => (Complex.I * (Real.sin s : ℂ)) * u)
          (Complex.I * (Real.sin s : ℂ)) w := by
        simpa using (hasDerivAt_id w).const_mul (Complex.I * (Real.sin s : ℂ))
      refine h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
      ring
    have hexp := (hlin.cexp).const_mul (Complex.I * (Real.sin s : ℂ))
    convert hexp using 1
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -((Real.sin s : ℂ) ^ 2 * Complex.exp (Complex.I * w * (Real.sin s : ℂ))) * hI2
  have hint := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ε := (1 : ℝ)) zero_lt_one hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
  exact hint.const_mul (1 / (2 * Real.pi : ℂ))

/-- **FM-27 (Part C — Bessel `ν = 0` ODE):**
    Directly from the integral definition `besselJ0`, for every `z : ℂ`:
    `z * J₀''(z) + J₀'(z) + z * J₀(z) = 0`. -/
theorem besselJ0_satisfies_ode (z : ℂ) :
    z * deriv (deriv besselJ0) z + deriv besselJ0 z + z * besselJ0 z = 0 := by
  rw [(besselJ0_hasDerivAt_second z).deriv, (besselJ0_hasDerivAt z).deriv, besselJ0]
  -- Apply FTC to `G(s) = cos s * exp(i z sin s)` on `[0, 2π]`
  let G : ℝ → ℂ := fun s => (Real.cos s : ℂ) * Complex.exp (Complex.I * z * (Real.sin s : ℂ))
  let G' : ℝ → ℂ := fun s =>
    (-(Real.sin s : ℂ) + Complex.I * z * (Real.cos s : ℂ) ^ 2) *
      Complex.exp (Complex.I * z * (Real.sin s : ℂ))
  have hG_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt G (G' s) s := by
    intro s _
    have hcos : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) (-(Real.sin s : ℂ)) s := by
      simpa using (Real.hasDerivAt_cos s).ofReal_comp
    have hsin : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) (Real.cos s : ℂ) s := by
      simpa using (Real.hasDerivAt_sin s).ofReal_comp
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * z * (Real.sin t : ℂ)))
        (Complex.exp (Complex.I * z * (Real.sin s : ℂ)) * (Complex.I * z * (Real.cos s : ℂ))) s :=
      (hsin.const_mul (Complex.I * z)).cexp
    convert hcos.mul hexp using 1
    dsimp only [G']
    ring
  have hG'_int : IntervalIntegrable G' volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous G').intervalIntegrable 0 (2 * Real.pi)
  have hftc : ∫ s in (0 : ℝ)..(2 * Real.pi), G' s = G (2 * Real.pi) - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hG'_int
  have hG_zero : G (2 * Real.pi) - G 0 = 0 := by
    simp [G, Real.cos_two_pi, Real.sin_two_pi]
  rw [hG_zero] at hftc
  have hI_int :
      ∫ s in (0 : ℝ)..(2 * Real.pi),
        (z * (-(Real.sin s : ℂ) ^ 2) * Complex.exp (Complex.I * z * (Real.sin s : ℂ)) +
          Complex.I * (Real.sin s : ℂ) * Complex.exp (Complex.I * z * (Real.sin s : ℂ)) +
          z * Complex.exp (Complex.I * z * (Real.sin s : ℂ))) = 0 := by
    have hpt :
        (fun s : ℝ =>
          z * (-(Real.sin s : ℂ) ^ 2) * Complex.exp (Complex.I * z * (Real.sin s : ℂ)) +
            Complex.I * (Real.sin s : ℂ) * Complex.exp (Complex.I * z * (Real.sin s : ℂ)) +
            z * Complex.exp (Complex.I * z * (Real.sin s : ℂ))) =
        fun s : ℝ => (-Complex.I) * G' s := by
      ext s
      dsimp only [G']
      have hsc : (Real.cos s : ℂ) ^ 2 + (Real.sin s : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq s
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination
        -(z * Complex.exp (Complex.I * z * (Real.sin s : ℂ))) * hsc +
        (z * (Real.cos s : ℂ) ^ 2 * Complex.exp (Complex.I * z * (Real.sin s : ℂ))) * hI2
    rw [hpt, intervalIntegral.integral_const_mul, hftc, mul_zero]
  have hint1 : IntervalIntegrable
      (fun s : ℝ => z * (-(Real.sin s : ℂ) ^ 2) * Complex.exp (Complex.I * z * (Real.sin s : ℂ)))
      volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have hint2 : IntervalIntegrable
      (fun s : ℝ => Complex.I * (Real.sin s : ℂ) * Complex.exp (Complex.I * z * (Real.sin s : ℂ)))
      volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have hint3 : IntervalIntegrable
      (fun s : ℝ => z * Complex.exp (Complex.I * z * (Real.sin s : ℂ)))
      volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  rw [intervalIntegral.integral_add (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2] at hI_int
  have hm1 :
      ∫ s in (0 : ℝ)..(2 * Real.pi),
        z * (-(Real.sin s : ℂ) ^ 2) * Complex.exp (Complex.I * z * (Real.sin s : ℂ)) =
      z * ∫ s in (0 : ℝ)..(2 * Real.pi),
        (-(Real.sin s : ℂ) ^ 2) * Complex.exp (Complex.I * z * (Real.sin s : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext s; ring
  have hm3 :
      ∫ s in (0 : ℝ)..(2 * Real.pi),
        z * Complex.exp (Complex.I * z * (Real.sin s : ℂ)) =
      z * ∫ s in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * z * (Real.sin s : ℂ)) :=
    intervalIntegral.integral_const_mul z _
  rw [hm1, hm3] at hI_int
  linear_combination (1 / (2 * Real.pi : ℂ)) * hI_int

/-- **FM-27 (Part D — Reduction to `bessel0Potential`):**
    For `w(t) = √t · J₀(t)` and every `x > 0`, `w''(x) = bessel0Potential x * w(x)`. -/
theorem besselJ0_to_bessel0Potential (x : ℝ) (hx : 0 < x) :
    let w : ℝ → ℂ := fun t => ((Real.sqrt t : ℝ) : ℂ) * besselJ0 (t : ℂ)
    deriv (deriv w) x = bessel0Potential (x : ℂ) * w x := by
  intro w
  have hw_deriv_pos : ∀ t : ℝ, 0 < t →
      HasDerivAt w
        (((1 / (2 * Real.sqrt t) : ℝ) : ℂ) * besselJ0 (t : ℂ) +
          ((Real.sqrt t : ℝ) : ℂ) * deriv besselJ0 (t : ℂ)) t := by
    intro t ht
    have hsq : HasDerivAt (fun u : ℝ => ((Real.sqrt u : ℝ) : ℂ))
        ((1 / (2 * Real.sqrt t) : ℝ) : ℂ) t := by
      have hr : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
        simpa [one_div] using Real.hasDerivAt_sqrt (ne_of_gt ht)
      simpa using hr.ofReal_comp
    have hJ : HasDerivAt (fun u : ℝ => besselJ0 (u : ℂ)) (deriv besselJ0 (t : ℂ)) t := by
      simpa using (besselJ0_hasDerivAt (t : ℂ)).differentiableAt.hasDerivAt.comp_ofReal
    exact hsq.mul hJ
  have hderiv_ev : deriv w =ᶠ[nhds x] fun t : ℝ =>
      ((1 / (2 * Real.sqrt t) : ℝ) : ℂ) * besselJ0 (t : ℂ) +
        ((Real.sqrt t : ℝ) : ℂ) * deriv besselJ0 (t : ℂ) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact (hw_deriv_pos t ht).deriv
  have hsq_x : HasDerivAt (fun u : ℝ => ((Real.sqrt u : ℝ) : ℂ))
      ((1 / (2 * Real.sqrt x) : ℝ) : ℂ) x := by
    have hr : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
      simpa [one_div] using Real.hasDerivAt_sqrt (ne_of_gt hx)
    simpa using hr.ofReal_comp
  have hinv_sq_x : HasDerivAt (fun u : ℝ => ((1 / (2 * Real.sqrt u) : ℝ) : ℂ))
      ((-(1 / (4 * x * Real.sqrt x)) : ℝ) : ℂ) x := by
    have hsq_r : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
      simpa [one_div] using Real.hasDerivAt_sqrt (ne_of_gt hx)
    have h2sq : HasDerivAt (fun u : ℝ => 2 * Real.sqrt u) (2 * (1 / (2 * Real.sqrt x))) x :=
      hsq_r.const_mul 2
    have hne : 2 * Real.sqrt x ≠ 0 := by positivity
    have hinv_r : HasDerivAt (fun u : ℝ => (2 * Real.sqrt u)⁻¹)
        (-(2 * (1 / (2 * Real.sqrt x))) / (2 * Real.sqrt x) ^ 2) x :=
      h2sq.inv hne
    have hval : -(2 * (1 / (2 * Real.sqrt x))) / (2 * Real.sqrt x) ^ 2 =
        -(1 / (4 * x * Real.sqrt x)) := by
      have hsq_sq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
      have hsq_ne : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx)
      have hx_ne : x ≠ 0 := ne_of_gt hx
      field_simp [hsq_ne, hx_ne]
      calc 2 * (4 * x * Real.sqrt x)
          = 8 * (Real.sqrt x) ^ 2 * Real.sqrt x := by rw [hsq_sq]; ring
        _ = 2 * Real.sqrt x * (2 * Real.sqrt x) ^ 2 := by ring
    rw [hval] at hinv_r
    have hinv_r' : HasDerivAt (fun u : ℝ => 1 / (2 * Real.sqrt u))
        (-(1 / (4 * x * Real.sqrt x))) x := by
      simpa [one_div] using hinv_r
    simpa using hinv_r'.ofReal_comp
  have hJ_x : HasDerivAt (fun u : ℝ => besselJ0 (u : ℂ)) (deriv besselJ0 (x : ℂ)) x := by
    simpa using (besselJ0_hasDerivAt (x : ℂ)).differentiableAt.hasDerivAt.comp_ofReal
  have hJ'_x : HasDerivAt (fun u : ℝ => deriv besselJ0 (u : ℂ))
      (deriv (deriv besselJ0) (x : ℂ)) x := by
    simpa using (besselJ0_hasDerivAt_second (x : ℂ)).differentiableAt.hasDerivAt.comp_ofReal
  have hsecond : HasDerivAt (deriv w)
      (((-(1 / (4 * x * Real.sqrt x)) : ℝ) : ℂ) * besselJ0 (x : ℂ) +
        ((1 / (2 * Real.sqrt x) : ℝ) : ℂ) * deriv besselJ0 (x : ℂ) +
        (((1 / (2 * Real.sqrt x) : ℝ) : ℂ) * deriv besselJ0 (x : ℂ) +
          ((Real.sqrt x : ℝ) : ℂ) * deriv (deriv besselJ0) (x : ℂ))) x :=
    ((hinv_sq_x.mul hJ_x).add (hsq_x.mul hJ'_x)).congr_of_eventuallyEq hderiv_ev
  rw [hsecond.deriv]
  have hode := besselJ0_satisfies_ode (x : ℂ)
  have hsq_ne : ((Real.sqrt x : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hx)
  have hx_ne : (x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hx
  have hsq_sq : ((Real.sqrt x : ℝ) : ℂ) ^ 2 = (x : ℂ) := by
    exact_mod_cast Real.sq_sqrt (le_of_lt hx)
  have hfac_ne : (4 * (x : ℂ) * ((Real.sqrt x : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hx_ne) hsq_ne
  dsimp only [w, bessel0Potential]
  push_cast
  apply mul_left_cancel₀ hfac_ne
  have hlhs :
      (4 * (x : ℂ) * ((Real.sqrt x : ℝ) : ℂ)) *
        (-(1 / (4 * (x : ℂ) * ((Real.sqrt x : ℝ) : ℂ))) * besselJ0 (x : ℂ) +
          1 / (2 * ((Real.sqrt x : ℝ) : ℂ)) * deriv besselJ0 (x : ℂ) +
          (1 / (2 * ((Real.sqrt x : ℝ) : ℂ)) * deriv besselJ0 (x : ℂ) +
            ((Real.sqrt x : ℝ) : ℂ) * deriv (deriv besselJ0) (x : ℂ))) =
      -besselJ0 (x : ℂ) + 4 * (x : ℂ) * deriv besselJ0 (x : ℂ) +
        4 * (x : ℂ) * ((Real.sqrt x : ℝ) : ℂ) ^ 2 * deriv (deriv besselJ0) (x : ℂ) := by
    field_simp [hsq_ne, hx_ne]
    ring
  have hrhs :
      (4 * (x : ℂ) * ((Real.sqrt x : ℝ) : ℂ)) *
        ((-1 - 1 / (4 * (x : ℂ) ^ 2)) * (((Real.sqrt x : ℝ) : ℂ) * besselJ0 (x : ℂ))) =
      (-4 * (x : ℂ) * ((Real.sqrt x : ℝ) : ℂ) ^ 2 -
        ((Real.sqrt x : ℝ) : ℂ) ^ 2 / (x : ℂ)) * besselJ0 (x : ℂ) := by
    field_simp [hsq_ne, hx_ne]
    ring
  rw [hlhs, hrhs, hsq_sq, div_self hx_ne]
  linear_combination 4 * (x : ℂ) * hode


/-- **FM-27 (Part D' — Reduction to `bessel0Potential` on `Complex.slitPlane`):**
    Extending `besselJ0_to_bessel0Potential` from `x > 0` to all `z ∈ Complex.slitPlane`,
    the holomorphic function `w(ζ) := Complex.exp (Complex.log ζ / 2) * besselJ0 ζ`
    satisfies `w''(z) = bessel0Potential z * w(z)`. -/
theorem besselJ0_to_bessel0Potential_slitPlane (z : ℂ) (hz : z ∈ Complex.slitPlane) :
    let w : ℂ → ℂ := fun ζ => Complex.exp (Complex.log ζ / 2) * besselJ0 ζ
    deriv (deriv w) z = bessel0Potential z * w z := by
  intro w
  let s : ℂ → ℂ := fun ζ => Complex.exp (Complex.log ζ / 2)
  have hs_deriv : ∀ ζ ∈ Complex.slitPlane, HasDerivAt s (s ζ / (2 * ζ)) ζ := by
    intro ζ hζ
    have hexp := ((Complex.hasDerivAt_log hζ).div_const 2).cexp
    refine hexp.congr_deriv ?_
    have hζ0 : ζ ≠ 0 := Complex.slitPlane_ne_zero hζ
    dsimp only [s]
    field_simp [hζ0]
    ring
  have hw_deriv : ∀ ζ ∈ Complex.slitPlane,
      HasDerivAt w ((s ζ / (2 * ζ)) * besselJ0 ζ + s ζ * deriv besselJ0 ζ) ζ := by
    intro ζ hζ
    exact (hs_deriv ζ hζ).mul (besselJ0_hasDerivAt ζ).differentiableAt.hasDerivAt
  have hw'_ev : deriv w =ᶠ[nhds z] fun ζ : ℂ =>
      (s ζ / (2 * ζ)) * besselJ0 ζ + s ζ * deriv besselJ0 ζ := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with ζ hζ
    exact (hw_deriv ζ hζ).deriv
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have h2z_deriv : HasDerivAt (fun η : ℂ => 2 * η) 2 z := by
    simpa using (hasDerivAt_id z).const_mul (2 : ℂ)
  have hterm1_coeff : HasDerivAt (fun η : ℂ => s η / (2 * η))
      ((s z / (2 * z) * (2 * z) - s z * 2) / (2 * z) ^ 2) z :=
    (hs_deriv z hz).div h2z_deriv (mul_ne_zero two_ne_zero hz0)
  have hJ1 : HasDerivAt besselJ0 (deriv besselJ0 z) z :=
    (besselJ0_hasDerivAt z).differentiableAt.hasDerivAt
  have hJ2 : HasDerivAt (deriv besselJ0) (deriv (deriv besselJ0) z) z :=
    (besselJ0_hasDerivAt_second z).differentiableAt.hasDerivAt
  have hw'' : HasDerivAt (deriv w)
      (((s z / (2 * z) * (2 * z) - s z * 2) / (2 * z) ^ 2) * besselJ0 z +
        (s z / (2 * z)) * deriv besselJ0 z +
        ((s z / (2 * z)) * deriv besselJ0 z + s z * deriv (deriv besselJ0) z)) z :=
    ((hterm1_coeff.mul hJ1).add ((hs_deriv z hz).mul hJ2)).congr_of_eventuallyEq hw'_ev
  rw [hw''.deriv]
  have hode := besselJ0_satisfies_ode z
  have h4z2 : (4 * z ^ 2 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hz0)
  dsimp only [w, bessel0Potential]
  apply mul_left_cancel₀ h4z2
  have hlhs : (4 * z ^ 2) *
      (((s z / (2 * z) * (2 * z) - s z * 2) / (2 * z) ^ 2) * besselJ0 z +
        (s z / (2 * z)) * deriv besselJ0 z +
        ((s z / (2 * z)) * deriv besselJ0 z + s z * deriv (deriv besselJ0) z)) =
      s z * (-besselJ0 z + 4 * z * deriv besselJ0 z + 4 * z ^ 2 * deriv (deriv besselJ0) z) := by
    field_simp [hz0]
    ring
  have hrhs : (4 * z ^ 2) * ((-1 - 1 / (4 * z ^ 2)) * (s z * besselJ0 z)) =
      s z * (-4 * z ^ 2 * besselJ0 z - besselJ0 z) := by
    field_simp [hz0]
    ring
  rw [hlhs, hrhs]
  linear_combination 4 * z * s z * hode

/-- **FM-27 (Part E — Global Branch-Cut-Free Complex Riccati Bridge on `ℂ \ {0}`):**
    For every `z : ℂ` with `z ≠ 0` and `besselJ0 z ≠ 0`, the single-valued meromorphic
    logarithmic derivative `ω(ζ) = 1 / (2 ζ) + J₀'(ζ) / J₀(ζ)` satisfies the exact complex
    Riccati equation `ω'(z) + ω(z)² = bessel0Potential z` of Theorem 5 without branch cuts. -/
theorem besselJ0_logDeriv_riccati (z : ℂ) (hz : z ≠ 0) (hJ : besselJ0 z ≠ 0) :
    let ω : ℂ → ℂ := fun ζ => 1 / (2 * ζ) + deriv besselJ0 ζ / besselJ0 ζ
    deriv ω z + (ω z) ^ 2 = bessel0Potential z := by
  intro ω
  have h1 : HasDerivAt (fun ζ : ℂ => 1 / (2 * ζ)) (-(1 / (2 * z ^ 2))) z := by
    have h2z : HasDerivAt (fun ζ : ℂ => 2 * ζ) 2 z := by
      simpa using (hasDerivAt_id z).const_mul (2 : ℂ)
    have hinv := h2z.inv (mul_ne_zero two_ne_zero hz)
    have hfun : (fun ζ : ℂ => 1 / (2 * ζ)) = fun ζ => (2 * ζ)⁻¹ := by ext ζ; simp [one_div]
    rw [hfun]
    refine hinv.congr_deriv ?_
    field_simp [hz]
    ring
  have hJ1 : HasDerivAt besselJ0 (deriv besselJ0 z) z :=
    (besselJ0_hasDerivAt z).differentiableAt.hasDerivAt
  have hJ2 : HasDerivAt (deriv besselJ0) (deriv (deriv besselJ0) z) z :=
    (besselJ0_hasDerivAt_second z).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun ζ : ℂ => deriv besselJ0 ζ / besselJ0 ζ)
      ((deriv (deriv besselJ0) z * besselJ0 z - deriv besselJ0 z * deriv besselJ0 z) /
        besselJ0 z ^ 2) z := hJ2.div hJ1 hJ
  have hω : HasDerivAt ω
      (-(1 / (2 * z ^ 2)) +
        (deriv (deriv besselJ0) z * besselJ0 z - deriv besselJ0 z * deriv besselJ0 z) /
          besselJ0 z ^ 2) z := h1.add h2
  rw [hω.deriv]
  dsimp only [ω, bessel0Potential]
  have hode := besselJ0_satisfies_ode z
  have hden : (4 * z ^ 2 * besselJ0 z ^ 2) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hz)) (pow_ne_zero 2 hJ)
  apply mul_left_cancel₀ hden
  have hL : (4 * z ^ 2 * besselJ0 z ^ 2) *
      ((-(1 / (2 * z ^ 2)) +
        (deriv (deriv besselJ0) z * besselJ0 z - deriv besselJ0 z * deriv besselJ0 z) /
          besselJ0 z ^ 2) +
        (1 / (2 * z) + deriv besselJ0 z / besselJ0 z) ^ 2) =
      4 * z * besselJ0 z * (z * deriv (deriv besselJ0) z + deriv besselJ0 z) - besselJ0 z ^ 2 := by
    field_simp [hz, hJ]
    ring
  have hR : (4 * z ^ 2 * besselJ0 z ^ 2) * (-1 - 1 / (4 * z ^ 2)) =
      -4 * z ^ 2 * besselJ0 z ^ 2 - besselJ0 z ^ 2 := by
    field_simp [hz]
    ring
  rw [hL, hR]
  linear_combination 4 * z * besselJ0 z * hode

-- ============================================================================
-- Section 3 (FM-34 & Shared Construction): Wound Circles & Unit Circle Witness
-- ============================================================================

/-- Explicit planar circle of constant curvature `κ₀ > 0` and zero torsion:
    `γ(s) = (sin(κ₀ s) / κ₀, (1 - cos(κ₀ s)) / κ₀, 0)`. -/
noncomputable def circleCurve (κ₀ : ℝ) (s : ℝ) : Fin 3 → ℝ :=
  ![Real.sin (κ₀ * s) / κ₀, (1 - Real.cos (κ₀ * s)) / κ₀, 0]

/-- Explicit Frenet/Bishop moving frame along the planar circle of curvature `κ₀`:
    `F(s) = R_z(κ₀ s) ∈ SO(3)`. -/
noncomputable def circleFrame (κ₀ : ℝ) (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos (κ₀ * s), -Real.sin (κ₀ * s), 0;
     Real.sin (κ₀ * s),  Real.cos (κ₀ * s), 0;
     0, 0, 1]

private lemma circleFrame_zero (κ₀ : ℝ) : circleFrame κ₀ 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [circleFrame]

private lemma circleCurve_zero (κ₀ : ℝ) : circleCurve κ₀ 0 = 0 := by
  ext i
  fin_cases i <;> simp [circleCurve]

private lemma circleFrame_isSO3 (κ₀ s : ℝ) : IsSO3 (circleFrame κ₀ s) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [circleFrame, Matrix.mul_apply, Fin.sum_univ_three]
    · nlinarith [Real.cos_sq_add_sin_sq (κ₀ * s)]
    · ring
    · ring
    · nlinarith [Real.cos_sq_add_sin_sq (κ₀ * s)]
  · rw [Matrix.det_fin_three]
    simp [circleFrame]
    nlinarith [Real.cos_sq_add_sin_sq (κ₀ * s)]

private lemma circleFrame_hasDerivAt (κ₀ s : ℝ) :
    HasDerivAt (circleFrame κ₀) (circleFrame κ₀ s * frenetMatrix κ₀ 0) s := by
  rw [hasDerivAt_pi]
  intro i
  rw [hasDerivAt_pi]
  intro j
  have hlin : HasDerivAt (fun t : ℝ => κ₀ * t) κ₀ s := by
    simpa using (hasDerivAt_id s).const_mul κ₀
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (κ₀ * t)) (-Real.sin (κ₀ * s) * κ₀) s :=
    (Real.hasDerivAt_cos (κ₀ * s)).comp s hlin
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (κ₀ * t)) (Real.cos (κ₀ * s) * κ₀) s :=
    (Real.hasDerivAt_sin (κ₀ * s)).comp s hlin
  fin_cases i <;> fin_cases j <;>
    simp [circleFrame, frenetMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  · convert hcos using 1; ring
  · convert hsin.neg using 1
  · exact hasDerivAt_const s (0 : ℝ)
  · convert hsin using 1
  · convert hcos using 1; ring
  · exact hasDerivAt_const s (0 : ℝ)
  · exact hasDerivAt_const s (0 : ℝ)
  · exact hasDerivAt_const s (0 : ℝ)
  · exact hasDerivAt_const s (1 : ℝ)

private lemma circleCurve_hasDerivAt (κ₀ : ℝ) (hκ : κ₀ ≠ 0) (s : ℝ) (i : Fin 3) :
    HasDerivAt (fun t => circleCurve κ₀ t i) (circleFrame κ₀ s i 0) s := by
  have hlin : HasDerivAt (fun t : ℝ => κ₀ * t) κ₀ s := by
    simpa using (hasDerivAt_id s).const_mul κ₀
  fin_cases i
  · simp only [circleCurve, circleFrame, Matrix.cons_val_zero, Matrix.of_apply, Fin.isValue]
    have h := ((Real.hasDerivAt_sin (κ₀ * s)).comp s hlin).div_const κ₀
    convert h using 1
    field_simp [hκ]
  · simp only [circleCurve, circleFrame, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.of_apply, Matrix.cons_val_zero, Fin.isValue]
    have h := ((hasDerivAt_const s (1 : ℝ)).sub
      ((Real.hasDerivAt_cos (κ₀ * s)).comp s hlin)).div_const κ₀
    convert h using 1
    field_simp [hκ]
  · simp only [circleCurve, circleFrame, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.head_fin_const, Fin.isValue]
    exact hasDerivAt_const s (0 : ℝ)

private lemma circle_isFrenetSolution (κ₀ : ℝ) (hκ : 0 < κ₀) :
    IsFrenetSolution (twoParamFamily κ₀ 0 hκ) (circleCurve κ₀) (circleFrame κ₀) := by
  refine ⟨circleFrame_zero κ₀, circleCurve_zero κ₀, circleFrame_isSO3 κ₀, ?_, ?_⟩
  · intro s
    have hτ : (twoParamFamily κ₀ 0 hκ).τ s = 0 := by simp [twoParamFamily]
    have hκeq : (twoParamFamily κ₀ 0 hκ).κ s = κ₀ := rfl
    rw [hτ, hκeq]
    exact circleFrame_hasDerivAt κ₀ s
  · intro s i
    exact circleCurve_hasDerivAt κ₀ (ne_of_gt hκ) s i

private lemma circle_periodic_nat (k : ℕ) (s : ℝ) :
    circleFrame (k : ℝ) (s + 2 * Real.pi) = circleFrame (k : ℝ) s ∧
    circleCurve (k : ℝ) (s + 2 * Real.pi) = circleCurve (k : ℝ) s := by
  have harg : (k : ℝ) * (s + 2 * Real.pi) = (k : ℝ) * s + (k : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  have hcos : Real.cos ((k : ℝ) * (s + 2 * Real.pi)) = Real.cos ((k : ℝ) * s) := by
    rw [harg, Real.cos_add_int_mul_two_pi]
  have hsin : Real.sin ((k : ℝ) * (s + 2 * Real.pi)) = Real.sin ((k : ℝ) * s) := by
    rw [harg, Real.sin_add_int_mul_two_pi]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [circleFrame, hcos, hsin]
  · ext i
    fin_cases i <;> simp [circleCurve, hcos, hsin]

/-- Unit circle Frenet curvature-torsion data `(κ ≡ 1, τ ≡ 0)` of length `2π`. -/
noncomputable def unitCircleData : CurvatureTorsionData (2 * Real.pi) :=
  twoParamFamily 1 0 zero_lt_one

/-- Unit circle Bishop curvature data `(k₁ ≡ 1, k₂ ≡ 0, θ_B = 0)` of length `2π`. -/
noncomputable def unitCircleBishopData : BishopCurvatureData (2 * Real.pi) where
  hL := by linarith [Real.pi_pos]
  k₁ := fun _ => 1
  k₂ := fun _ => 0
  θ_B := 0
  hk₁_int := continuous_const.integrableOn_Icc
  hk₂_int := continuous_const.integrableOn_Icc
  hψ_quasiperiodic := fun _ => by simp [complexCurvature]

/-- Explicit unit circle curve `γ(s) = (sin s, 1 - cos s, 0)`. -/
noncomputable def unitCircleCurve : ℝ → Fin 3 → ℝ := circleCurve 1

/-- Explicit unit circle frame `F(s) = R_z(s) ∈ SO(3)`. -/
noncomputable def unitCircleFrame : ℝ → Matrix (Fin 3) (Fin 3) ℝ := circleFrame 1

/-- **FM-34 (Non-Vacuity Witness — Unit Circle):**
    The unit circle `(unitCircleData, unitCircleBishopData, unitCircleCurve, unitCircleFrame)`
    simultaneously inhabits `IsFrenetSolution`, `IsClosedCurveInR3`, `IsGloballyPeriodicCurve`,
    `IsBishopSolution`, `IsSmoothClosedBishopCurveInR3`, and `SpinorClosureConditions`. -/
theorem unitCircle_witness :
    IsFrenetSolution unitCircleData unitCircleCurve unitCircleFrame ∧
    IsClosedCurveInR3 (2 * Real.pi) unitCircleData ∧
    IsGloballyPeriodicCurve unitCircleCurve unitCircleFrame (2 * Real.pi) ∧
    IsBishopSolution unitCircleBishopData unitCircleCurve unitCircleFrame ∧
    IsSmoothClosedBishopCurveInR3 (2 * Real.pi) unitCircleBishopData ∧
    SpinorClosureConditions (2 * Real.pi) unitCircleData := by
  have hfrenet : IsFrenetSolution unitCircleData unitCircleCurve unitCircleFrame :=
    circle_isFrenetSolution 1 zero_lt_one
  have hper : IsGloballyPeriodicCurve unitCircleCurve unitCircleFrame (2 * Real.pi) := by
    intro s
    simpa [unitCircleCurve, unitCircleFrame] using circle_periodic_nat 1 s
  have hfc : FrameClosed unitCircleFrame (2 * Real.pi) := by
    have h0 := (hper 0).1
    simpa using h0
  have hpc : PositionClosed unitCircleCurve (2 * Real.pi) := by
    have h0 := (hper 0).2
    simpa using h0
  have hclosed : IsClosedCurveInR3 (2 * Real.pi) unitCircleData :=
    ⟨unitCircleCurve, unitCircleFrame, hfrenet, hfc, hpc⟩
  have hbishop_mat : bishopMatrix 1 0 = frenetMatrix 1 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bishopMatrix, frenetMatrix]
  have hbishop : IsBishopSolution unitCircleBishopData unitCircleCurve unitCircleFrame := by
    refine ⟨hfrenet.1, hfrenet.2.1, hfrenet.2.2.1, ?_, hfrenet.2.2.2.2⟩
    intro s
    have h := hfrenet.2.2.2.1 s
    have hτ : unitCircleData.τ s = 0 := by simp [unitCircleData, twoParamFamily]
    have hκ : unitCircleData.κ s = 1 := rfl
    rw [hτ, hκ, ← hbishop_mat] at h
    exact h
  have hbfc : BishopFrameClosed unitCircleFrame (2 * Real.pi) unitCircleBishopData.θ_B := by
    have hhol : bishopHolonomyMatrix 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [bishopHolonomyMatrix]
    simp only [BishopFrameClosed, unitCircleBishopData, hhol, mul_one]
    exact hfc
  have hγ_smooth : ContDiff ℝ (⊤ : ℕ∞) unitCircleCurve := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · change ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => Real.sin (1 * s) / 1)
      exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const 1
    · change ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (1 - Real.cos (1 * s)) / 1)
      exact (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).div_const 1
    · change ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => (0 : ℝ))
      exact contDiff_const
  have hF_smooth : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun s => unitCircleFrame s i j) := by
    intro i j
    fin_cases i <;> fin_cases j
    · change ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => Real.cos (1 * s))
      exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    · change ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => -Real.sin (1 * s))
      exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).neg
    · exact contDiff_const
    · change ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => Real.sin (1 * s))
      exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    · change ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => Real.cos (1 * s))
      exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
  have hsmooth_bishop : IsSmoothClosedBishopCurveInR3 (2 * Real.pi) unitCircleBishopData :=
    ⟨unitCircleCurve, unitCircleFrame, hγ_smooth, hF_smooth, hbishop, hbfc, hpc⟩
  have hspinor : SpinorClosureConditions (2 * Real.pi) unitCircleData :=
    (DG26.ProofT3Equiv.theorem3_spinor_characterization_full.1 (2 * Real.pi) unitCircleData).mp hclosed
  exact ⟨hfrenet, hclosed, hper, hbishop, hsmooth_bishop, hspinor⟩

-- ============================================================================
-- Section 4 (FM-25): Non-Algebraicity of Full SE(3) ClosedCurveLocus
-- ============================================================================

/-- Level-3 full SE(3) closure locus (position + frame closure) in the `(κ₀, α)` plane
    for the two-parameter family `twoParamFamily`. -/
def ClosedCurveLocus : Set (Fin 2 → ℝ) :=
  { p | ∃ hκ : 0 < p 0, IsClosedCurveInR3 (2 * Real.pi) (twoParamFamily (p 0) (p 1) hκ) }

lemma closedCurveLocus_subset_frameClosureLocus :
    ClosedCurveLocus ⊆ FrameClosureLocus := by
  rintro p ⟨hκ, γ, F, hsol, hfc, _⟩
  exact ⟨hκ, γ, F, hsol, hfc⟩

/-- Every positive integer point `(k, 0)` with `1 ≤ k` belongs to `ClosedCurveLocus`,
    witnessed by the `k`-wound planar circle `γ_k(s) = (sin(ks)/k, (1 - cos(ks))/k, 0)`. -/
theorem mem_closedCurveLocus_nat (k : ℕ) (hk : 1 ≤ k) :
    ![(k : ℝ), 0] ∈ ClosedCurveLocus := by
  have hκ : 0 < (![(k : ℝ), 0] : Fin 2 → ℝ) 0 := by
    simp only [Matrix.cons_val_zero]
    exact Nat.cast_pos.mpr (by omega)
  refine ⟨hκ, circleCurve (k : ℝ), circleFrame (k : ℝ), ?_, ?_, ?_⟩
  · simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using
      circle_isFrenetSolution (k : ℝ) (by simpa using hκ)
  · have h0 := (circle_periodic_nat k 0).1
    simpa [FrameClosed] using h0
  · have h0 := (circle_periodic_nat k 0).2
    simpa [PositionClosed] using h0

/-- The half-integer point `(1/2, 0)` does not belong to `ClosedCurveLocus`. -/
theorem not_mem_closedCurveLocus_half :
    ![(1 / 2 : ℝ), 0] ∉ ClosedCurveLocus := by
  intro hmem
  have hframe := closedCurveLocus_subset_frameClosureLocus hmem
  have hchar := (DG26.ProofT4Locus.theorem4_frame_closure_locus_char ![(1 / 2 : ℝ), 0]).mp hframe
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hchar
  have htr : floquetTrace ((1 / 2 : ℝ) : ℂ) ((0 : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_zero, DG26.ProofT4Axis.theorem4_axis_alpha_zero]
    have harg : (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 := by
      push_cast; ring
    rw [harg, Complex.cos_pi_div_two, mul_zero]
  rcases hchar.2 with h2 | hm2
  · rw [htr] at h2; norm_num at h2
  · rw [htr] at hm2; norm_num at hm2

/-- **FM-25 (Global Non-Algebraicity of the Full SE(3) Closure Locus):**
    `ClosedCurveLocus` is not the zero locus in `ℝ_{>0} × ℝ` of any finite system
    of real polynomials `Ps : Finset (MvPolynomial (Fin 2) ℝ)`. -/
theorem theorem_se3_closedCurveLocus_non_algebraic :
    ¬ ∃ (Ps : Finset (MvPolynomial (Fin 2) ℝ)),
      ∀ p : Fin 2 → ℝ, 0 < p 0 →
        (p ∈ ClosedCurveLocus ↔ ∀ P ∈ Ps, MvPolynomial.eval p P = 0) := by
  rintro ⟨Ps, hPs⟩
  have hhalf_pos : 0 < (![(1 / 2 : ℝ), 0] : Fin 2 → ℝ) 0 := by norm_num
  have hnot_all : ¬ ∀ P ∈ Ps, MvPolynomial.eval ![(1 / 2 : ℝ), 0] P = 0 := by
    intro hall
    exact not_mem_closedCurveLocus_half ((hPs ![(1 / 2 : ℝ), 0] hhalf_pos).mpr hall)
  push_neg at hnot_all
  obtain ⟨P, hP_mem, hP_ne⟩ := hnot_all
  let q : Polynomial ℝ :=
    (MvPolynomial.finSuccEquiv ℝ 1 P).map (MvPolynomial.eval (fun _ : Fin 1 => (0 : ℝ)))
  have hq_eval : ∀ x : ℝ, q.eval x = MvPolynomial.eval ![x, 0] P := by
    intro x
    dsimp only [q]
    have hvec : (Fin.cons x (fun _ : Fin 1 => (0 : ℝ)) : Fin 2 → ℝ) = ![x, 0] := by
      ext i
      fin_cases i <;> rfl
    rw [← MvPolynomial.eval_eq_eval_mv_eval', hvec]
  have hq_ne : q ≠ 0 := by
    intro hq0
    apply hP_ne
    rw [← hq_eval (1 / 2 : ℝ), hq0, Polynomial.eval_zero]
  have hinf_roots : { x : ℝ | q.IsRoot x }.Infinite := by
    have hinf_nat : (Set.Ici (1 : ℕ)).Infinite := Set.Ici_infinite 1
    have hinf_img : (Nat.cast '' Set.Ici (1 : ℕ) : Set ℝ).Infinite :=
      hinf_nat.image (Nat.cast_injective.injOn)
    refine hinf_img.mono ?_
    rintro x ⟨k, hk, rfl⟩
    have hk1 : 1 ≤ k := Set.mem_Ici.mp hk
    rw [Set.mem_setOf_eq, Polynomial.IsRoot.def, hq_eval]
    have hk_pos : 0 < (![(k : ℝ), 0] : Fin 2 → ℝ) 0 := by
      simp only [Matrix.cons_val_zero]
      exact Nat.cast_pos.mpr (by omega)
    exact (hPs ![(k : ℝ), 0] hk_pos).mp (mem_closedCurveLocus_nat k hk1) P hP_mem
  exact hq_ne (Polynomial.eq_zero_of_infinite_isRoot q hinf_roots)


end DG26.ProofFormalBridgesSE3
