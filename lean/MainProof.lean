import TheoremStatements
import Proof_Periodicity
import Proof_T1_Case1
import Proof_T1_Case2
import Proof_T2_Fenchel
import Proof_T3_Equiv
import Proof_T4_Axis
import Proof_T4_Analytic
import Proof_T4_Locus
import Proof_T5_Case1
import Proof_T5_Case2
import Proof_T5_BesselDeriv
import Proof_FormalBridges_SE3
import Proof_Theorem6_Residual
import Proof_CategoryA_Part1
import Proof_CategoryA_Part2
import Proof_CategoryB_Liouvillian
import Proof_CategoryB_MagnusSpectral
import Proof_CategoryB_PicardVessiot
import Proof_CategoryB_MagnusConvergence
import Proof_CategoryB_MagnusPi
import Proof_CategoryB_KovacicStructure
import Proof_CategoryB_SL2Classification
import Proof_CategoryB_FiniteGapObstruction
import Proof_CategoryB_PicardVessiotExistence

/-!
# Formal Verification of Six Theorems on the Closed Curve Problem in R^3

Assembles `GlobalPeriodicityEquiv_Statement` (`Statements/CoreDefinitions.lean`) and
all six separate theorem statements (`Statements/Statement_T1.lean` through `Statement_T6.lean`)
into `DG26.MainProof.dg26_all_statements_proved`, and unifies them with all
SE(3) bridges (`Proof_FormalBridges_SE3`, including the constructive `Complex.slitPlane`
bridges and the branch-cut-free Riccati bridge), Theorem 6 (`Proof_Theorem6_Residual`),
all Category-A analytic/geometric completions (`Proof_CategoryA_Part1`,
`Proof_CategoryA_Part2`), and all nine Category-B structural modules
(`Proof_CategoryB_Liouvillian` through `Proof_CategoryB_PicardVessiotExistence`,
including the `su(2)` spinorial norm `‖M_B‖₂ = κ/2` and universe-0 instantiations of all
polymorphic algebraic/analytic theorems) into
`DG26.MainProof.dg26_all_with_theorem6_residual_proved`, with zero `sorry`, zero `admit`,
zero `grind`, and zero custom `axiom`.
-/

namespace DG26.MainProof

open DG26.TheoremStatements
open Filter Topology

private lemma tendsto_inv_pow_atTop_norm (n : ℕ) (hn : 0 < n) :
    Tendsto (fun z : ℂ => (z ^ n)⁻¹) (comap norm atTop) (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : Tendsto (fun z : ℂ => ‖z‖) (comap norm atTop) atTop := tendsto_comap
  have hpow : Tendsto (fun z : ℂ => ‖z‖ ^ n) (comap norm atTop) atTop :=
    (tendsto_pow_atTop (Nat.ne_of_gt hn)).comp hnorm
  simpa [norm_inv, norm_pow] using tendsto_inv_atTop_zero.comp hpow

private lemma tendsto_norm_sq_mul_atTop_of_tendsto_nonzero
    {f : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hf : Tendsto f (comap norm atTop) (nhds c)) :
    Tendsto (fun z : ℂ => ‖z ^ 2 * f z‖) (comap norm atTop) atTop := by
  have hnorm_z2 : Tendsto (fun z : ℂ => ‖z‖ ^ 2) (comap norm atTop) atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_comap
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  simpa [norm_mul, norm_pow] using Filter.Tendsto.atTop_mul_pos hc_pos hnorm_z2 hf.norm

private lemma theorem1_case3_limit_zero (κ₀ α : ℂ) :
    Tendsto (fun z : ℂ => z ^ 4 * kovacicPotential κ₀ α z)
      (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds (α ^ 2 / 4)) := by
  have heq :
      (fun z : ℂ => z ^ 4 * kovacicPotential κ₀ α z) =ᶠ[nhdsWithin 0 {(0 : ℂ)}ᶜ]
      (fun z : ℂ =>
        α ^ 2 / 4 * z ^ 4 - α / 2 * z ^ 3 +
          ((κ₀ ^ 2 - 1) / 4 + α ^ 2 / 2) * z ^ 2 +
          α / 2 * z + α ^ 2 / 4) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz
    simp only [kovacicPotential]
    field_simp [hz0]
    ring_nf
    field_simp [hz0]
    ring
  rw [tendsto_congr' heq]
  have hcont : Continuous (fun z : ℂ =>
      α ^ 2 / 4 * z ^ 4 - α / 2 * z ^ 3 +
        ((κ₀ ^ 2 - 1) / 4 + α ^ 2 / 2) * z ^ 2 +
        α / 2 * z + α ^ 2 / 4) := by fun_prop
  simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma theorem1_case3_limit_inf (κ₀ α : ℂ) :
    Tendsto (kovacicPotential κ₀ α) (comap norm atTop) (nhds (α ^ 2 / 4)) := by
  have h1 : Tendsto (fun z : ℂ => α / (2 * z)) (comap norm atTop) (nhds 0) := by
    convert (tendsto_inv_pow_atTop_norm 1 (by decide)).const_mul (α / 2) using 1
    · ext z; simp only [pow_one, div_eq_mul_inv, mul_inv]; ring
    · simp only [mul_zero]
  have h2 : Tendsto (fun z : ℂ => ((κ₀ ^ 2 - 1) / 4 + α ^ 2 / 2) / z ^ 2)
      (comap norm atTop) (nhds 0) := by
    convert (tendsto_inv_pow_atTop_norm 2 (by decide)).const_mul ((κ₀ ^ 2 - 1) / 4 + α ^ 2 / 2) using 1
    simp only [mul_zero]
  have h3 : Tendsto (fun z : ℂ => α / (2 * z ^ 3)) (comap norm atTop) (nhds 0) := by
    convert (tendsto_inv_pow_atTop_norm 3 (by decide)).const_mul (α / 2) using 1
    · ext z; simp only [div_eq_mul_inv, mul_inv]; ring
    · simp only [mul_zero]
  have h4 : Tendsto (fun z : ℂ => α ^ 2 / (4 * z ^ 4)) (comap norm atTop) (nhds 0) := by
    convert (tendsto_inv_pow_atTop_norm 4 (by decide)).const_mul (α ^ 2 / 4) using 1
    · ext z; simp only [div_eq_mul_inv, mul_inv]; ring
    · simp only [mul_zero]
  have hsum := (((tendsto_const_nhds (x := α ^ 2 / 4)).sub h1).add h2).add h3 |>.add h4
  have hval : α ^ 2 / 4 - 0 + 0 + 0 + 0 = α ^ 2 / 4 := by ring
  rw [hval] at hsum
  exact hsum

private theorem theorem1_case3_full (κ₀ α : ℂ) (hα : α ≠ 0) :
    Tendsto (fun z : ℂ => z ^ 4 * kovacicPotential κ₀ α z)
      (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds (α ^ 2 / 4)) ∧
    α ^ 2 / 4 ≠ 0 ∧
    Tendsto (fun z : ℂ => ‖z ^ 2 * kovacicPotential κ₀ α z‖)
      (nhdsWithin 0 {(0 : ℂ)}ᶜ) atTop ∧
    Tendsto (fun z : ℂ => kovacicPotential κ₀ α z)
      (comap norm atTop) (nhds (α ^ 2 / 4)) ∧
    Tendsto (fun z : ℂ => ‖z ^ 2 * kovacicPotential κ₀ α z‖)
      (comap norm atTop) atTop := by
  have h0_lim := theorem1_case3_limit_zero κ₀ α
  have hinf_lim := theorem1_case3_limit_inf κ₀ α
  have hc : α ^ 2 / 4 ≠ 0 := div_ne_zero (pow_ne_zero 2 hα) (by norm_num)
  have hc_pos : 0 < ‖α ^ 2 / 4‖ := norm_pos_iff.mpr hc
  refine ⟨h0_lim, hc, ?_, hinf_lim, tendsto_norm_sq_mul_atTop_of_tendsto_nonzero hc hinf_lim⟩
  have h_inv_z2 : Tendsto (fun z : ℂ => (‖z‖ ^ 2)⁻¹) (nhdsWithin 0 {(0 : ℂ)}ᶜ) atTop := by
    have hnorm0 : Tendsto (fun z : ℂ => ‖z‖ ^ 2) (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : Continuous (fun z : ℂ => ‖z‖ ^ 2) := by fun_prop
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact sq_pos_of_pos (norm_pos_iff.mpr hz)
    exact tendsto_inv_nhdsGT_zero.comp hnorm0
  have hmul := Filter.Tendsto.atTop_mul_pos hc_pos h_inv_z2 h0_lim.norm
  have heq : (fun z : ℂ => (‖z‖ ^ 2)⁻¹ * ‖z ^ 4 * kovacicPotential κ₀ α z‖)
      =ᶠ[nhdsWithin 0 {(0 : ℂ)}ᶜ] (fun z : ℂ => ‖z ^ 2 * kovacicPotential κ₀ α z‖) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzn2 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    field_simp [hzn2]
    ring
  exact hmul.congr' heq

private theorem theorem5_case3_full :
    Tendsto bessel0Potential (comap norm atTop) (nhds (-1 : ℂ)) ∧
    Tendsto (fun x : ℂ => ‖x ^ 2 * bessel0Potential x‖) (comap norm atTop) atTop := by
  have hinf : Tendsto bessel0Potential (comap norm atTop) (nhds (-1 : ℂ)) := by
    have h2 : Tendsto (fun x : ℂ => (1 : ℂ) / (4 * x ^ 2)) (comap norm atTop) (nhds 0) := by
      convert (tendsto_inv_pow_atTop_norm 2 (by decide)).const_mul ((1 : ℂ) / 4) using 1
      · ext x; simp only [div_eq_mul_inv, mul_inv]; ring
      · simp only [mul_zero]
    convert (tendsto_const_nhds (x := (-1 : ℂ))).sub h2 using 1
    simp only [sub_zero]
  exact ⟨hinf, tendsto_norm_sq_mul_atTop_of_tendsto_nonzero (by norm_num) hinf⟩

/-- **Complete Formal Proof of Theorem 1 (Kovacic Obstruction, Cases 1, 2, and 3).** -/
theorem theorem1_full : Theorem1_KovacicObstruction_Statement := by
  intro κ₀ α hκ hα
  exact ⟨DG26.ProofT1Case1.theorem1_case1_full κ₀ α hκ hα,
         DG26.ProofT1Case2.theorem1_case2_full κ₀ α hκ hα,
         theorem1_case3_full (κ₀ : ℂ) (α : ℂ) (Complex.ofReal_ne_zero.mpr hα)⟩

/-- **Complete Formal Proof of Theorem 2 (Magnus-Fenchel Universal Violation).** -/
theorem theorem2_full : Theorem2_MagnusFenchel_Statement :=
  DG26.ProofT2Fenchel.theorem2_magnus_fenchel_full

/-- **Complete Formal Proof of Theorem 3 (Spinor & Chen Series Characterization).** -/
theorem theorem3_full : Theorem3_SpinorCharacterization_Statement :=
  DG26.ProofT3Equiv.theorem3_spinor_characterization_full

/-- **Complete Formal Proof of Theorem 4 (Floquet Discriminant & Zariski-Density).** -/
theorem theorem4_full : Theorem4_Transcendence_Statement :=
  ⟨DG26.ProofT4Locus.theorem4_frame_closure_locus_char,
   DG26.ProofT4Analytic.theorem4_diff_k0,
   DG26.ProofT4Analytic.theorem4_diff_alpha,
   DG26.ProofT4Analytic.theorem4_exp_bound,
   DG26.ProofT4Axis.theorem4_axis_alpha_zero,
   DG26.ProofT4Locus.theorem4_zariski_dense,
   DG26.ProofT4Locus.theorem4_non_algebraic⟩

/-- **Complete Formal Proof of Theorem 5 (Bessel `J_0` Identity & Kovacic Obstruction).** -/
theorem theorem5_full : Theorem5_BesselParametricObstruction_Statement :=
  ⟨DG26.ProofT5BesselDeriv.theorem5_bessel_second_deriv,
   DG26.ProofT5Case1.theorem5_case1_full,
   DG26.ProofT5Case2.theorem5_case2_full,
   theorem5_case3_full⟩

/-- **Master Certification Theorem (100% of `DG26.TheoremStatements`).** -/
theorem dg26_all_statements_proved :
    GlobalPeriodicityEquiv_Statement ∧
    Theorem1_KovacicObstruction_Statement ∧
    Theorem2_MagnusFenchel_Statement ∧
    Theorem3_SpinorCharacterization_Statement ∧
    Theorem4_Transcendence_Statement ∧
    Theorem5_BesselParametricObstruction_Statement :=
  ⟨DG26.ProofPeriodicity.global_periodicity_equiv,
   theorem1_full,
   theorem2_full,
   theorem3_full,
   theorem4_full,
   theorem5_full⟩

/-- **Extended Master Certification Theorem (100% of `DG26.TheoremStatements` + Formal Bridges
    FM-21, FM-27, FM-34, and SE(3) Non-Algebraicity FM-25).** -/
theorem dg26_all_statements_and_bridges_proved :
    (GlobalPeriodicityEquiv_Statement ∧
      Theorem1_KovacicObstruction_Statement ∧
      Theorem2_MagnusFenchel_Statement ∧
      Theorem3_SpinorCharacterization_Statement ∧
      Theorem4_Transcendence_Statement ∧
      Theorem5_BesselParametricObstruction_Statement) ∧
    (∀ (κ₀ α : ℂ) (φ₁ φ₂ : ℝ → ℂ) (w : ℂ → ℂ) (a b s : ℝ),
      b - a < 2 * Real.pi →
      s ∈ Set.Ioo a b →
      (∀ t : ℝ, HasDerivAt φ₁
        (-(Complex.I / 2) * (2 * α * (Real.cos t : ℂ)) * φ₁ t + (κ₀ / 2) * φ₂ t) t) →
      (∀ t : ℝ, HasDerivAt φ₂
        (-(κ₀ / 2) * φ₁ t + (Complex.I / 2) * (2 * α * (Real.cos t : ℂ)) * φ₂ t) t) →
      (∀ t ∈ Set.Ioo a b,
        w (Complex.exp (Complex.I * (t : ℂ))) =
          Complex.exp (Complex.I * (t : ℂ) / 2) * φ₁ t) →
      (∀ t ∈ Set.Ioo a b, DifferentiableAt ℂ w (Complex.exp (Complex.I * (t : ℂ)))) →
      DifferentiableAt ℂ (deriv w) (Complex.exp (Complex.I * (s : ℂ))) →
        deriv (deriv w) (Complex.exp (Complex.I * (s : ℂ))) =
          kovacicPotential κ₀ α (Complex.exp (Complex.I * (s : ℂ))) *
            w (Complex.exp (Complex.I * (s : ℂ)))) ∧
    ((∀ z : ℂ, z * deriv (deriv besselJ0) z + deriv besselJ0 z + z * besselJ0 z = 0) ∧
      (∀ x : ℝ, 0 < x →
        let w : ℝ → ℂ := fun t => ((Real.sqrt t : ℝ) : ℂ) * besselJ0 (t : ℂ)
        deriv (deriv w) x = bessel0Potential (x : ℂ) * w x)) ∧
    (IsFrenetSolution DG26.ProofFormalBridgesSE3.unitCircleData
        DG26.ProofFormalBridgesSE3.unitCircleCurve
        DG26.ProofFormalBridgesSE3.unitCircleFrame ∧
      IsClosedCurveInR3 (2 * Real.pi) DG26.ProofFormalBridgesSE3.unitCircleData ∧
      IsGloballyPeriodicCurve DG26.ProofFormalBridgesSE3.unitCircleCurve
        DG26.ProofFormalBridgesSE3.unitCircleFrame (2 * Real.pi) ∧
      IsBishopSolution DG26.ProofFormalBridgesSE3.unitCircleBishopData
        DG26.ProofFormalBridgesSE3.unitCircleCurve
        DG26.ProofFormalBridgesSE3.unitCircleFrame ∧
      IsSmoothClosedBishopCurveInR3 (2 * Real.pi)
        DG26.ProofFormalBridgesSE3.unitCircleBishopData ∧
      SpinorClosureConditions (2 * Real.pi) DG26.ProofFormalBridgesSE3.unitCircleData) ∧
    (¬ ∃ (Ps : Finset (MvPolynomial (Fin 2) ℝ)),
      ∀ p : Fin 2 → ℝ, 0 < p 0 →
        (p ∈ DG26.ProofFormalBridgesSE3.ClosedCurveLocus ↔
          ∀ P ∈ Ps, MvPolynomial.eval p P = 0)) :=
  ⟨dg26_all_statements_proved,
   DG26.ProofFormalBridgesSE3.twoParam_spinor_to_kovacicPotential,
   ⟨DG26.ProofFormalBridgesSE3.besselJ0_satisfies_ode,
    DG26.ProofFormalBridgesSE3.besselJ0_to_bessel0Potential⟩,
   DG26.ProofFormalBridgesSE3.unitCircle_witness,
   DG26.ProofFormalBridgesSE3.theorem_se3_closedCurveLocus_non_algebraic⟩

#print axioms dg26_all_statements_proved
#print axioms dg26_all_statements_and_bridges_proved

/-- **Theorem 6 (Full Formal Statement from `Statements/Statement_T6.lean`).** -/
theorem theorem6_full : Theorem6_ResidualSE3_Statement :=
  ⟨DG26.ProofTheorem6Residual.struveH0_satisfies_inhom_bessel_ode,
   fun α => ⟨DG26.ProofCategoryAPart1.besselJ0_ofReal_im_zero α,
             DG26.ProofCategoryAPart1.struveH0_ofReal_im_zero α⟩,
   DG26.ProofCategoryAPart1.struveH0_not_in_homog_bessel_kernel,
   DG26.ProofTheorem6Residual.theorem6_se3_first_order_bessel_struve,
   DG26.ProofCategoryAPart2.twoParamDisp_y_eq_zero_of_floquetTrace_eq_two,
   DG26.ProofTheorem6Residual.theorem6_infinite_fourier_support,
   DG26.ProofTheorem6Residual.besselJNat_ne_zero_of_large,
   DG26.ProofCategoryAPart1.besselJNat_superexp_bound⟩

/-- **Unified Full Master Certification Theorem:**
    Unifies 100% of `DG26.TheoremStatements` + all Formal Bridges (`Proof_FormalBridges_SE3`)
    + Theorem 6 Residual SE(3) Obstruction (`Proof_Theorem6_Residual`)
    + Category-A Completions Part 1 (`Proof_CategoryA_Part1`: super-exponential Bessel decay,
      Bishop global periodicity, global SE(3) Frenet uniqueness, T1 gauge bridge from
      `IsSpinorSolution`, $C^{1,1}$ Lipschitz regularity, moments/Fourier non-algebraicity,
      and Theorem 6 final bridges)
    + Category-A Completions Part 2 (`Proof_CategoryA_Part2`: joint holomorphy of `floquetTrace`
      in `ℂ × ℂ` via Osgood's lemma, formal witnesses N1/N3/C2, exact symmetry reduction
      `Δγ₂ = 0` on the `Δ = 2` branch, and Bishop frame existence / parallel transport)
    + All 9 Category-B Structural Modules (`Proof_CategoryB_Liouvillian`,
      `Proof_CategoryB_MagnusSpectral`, `Proof_CategoryB_PicardVessiot`,
      `Proof_CategoryB_MagnusConvergence`, `Proof_CategoryB_MagnusPi`,
      `Proof_CategoryB_KovacicStructure`, `Proof_CategoryB_SL2Classification`,
      `Proof_CategoryB_FiniteGapObstruction`, `Proof_CategoryB_PicardVessiotExistence`),
      including the constructive `Complex.slitPlane` bridges, `su(2)` spinorial norm
      `‖M_B‖₂ = κ/2`, and universe-0 instantiations of all 9 polymorphic theorems. -/
theorem dg26_all_with_theorem6_residual_proved :
    -- 1. GlobalPeriodicityEquiv_Statement + Theorems 1–5 + all 4 Formal Bridges (FM-21, FM-27, FM-34, FM-25)
    ((GlobalPeriodicityEquiv_Statement ∧
      Theorem1_KovacicObstruction_Statement ∧
      Theorem2_MagnusFenchel_Statement ∧
      Theorem3_SpinorCharacterization_Statement ∧
      Theorem4_Transcendence_Statement ∧
      Theorem5_BesselParametricObstruction_Statement) ∧
      (∀ (κ₀ α : ℂ) (φ₁ φ₂ : ℝ → ℂ) (w : ℂ → ℂ) (a b s : ℝ),
        b - a < 2 * Real.pi →
        s ∈ Set.Ioo a b →
        (∀ t : ℝ, HasDerivAt φ₁
          (-(Complex.I / 2) * (2 * α * (Real.cos t : ℂ)) * φ₁ t + (κ₀ / 2) * φ₂ t) t) →
        (∀ t : ℝ, HasDerivAt φ₂
          (-(κ₀ / 2) * φ₁ t + (Complex.I / 2) * (2 * α * (Real.cos t : ℂ)) * φ₂ t) t) →
        (∀ t ∈ Set.Ioo a b,
          w (Complex.exp (Complex.I * (t : ℂ))) =
            Complex.exp (Complex.I * (t : ℂ) / 2) * φ₁ t) →
        (∀ t ∈ Set.Ioo a b, DifferentiableAt ℂ w (Complex.exp (Complex.I * (t : ℂ)))) →
        DifferentiableAt ℂ (deriv w) (Complex.exp (Complex.I * (s : ℂ))) →
          deriv (deriv w) (Complex.exp (Complex.I * (s : ℂ))) =
            kovacicPotential κ₀ α (Complex.exp (Complex.I * (s : ℂ))) *
              w (Complex.exp (Complex.I * (s : ℂ)))) ∧
      ((∀ z : ℂ, z * deriv (deriv besselJ0) z + deriv besselJ0 z + z * besselJ0 z = 0) ∧
        (∀ x : ℝ, 0 < x →
          let w : ℝ → ℂ := fun t => ((Real.sqrt t : ℝ) : ℂ) * besselJ0 (t : ℂ)
          deriv (deriv w) x = bessel0Potential (x : ℂ) * w x)) ∧
      (IsFrenetSolution DG26.ProofFormalBridgesSE3.unitCircleData
          DG26.ProofFormalBridgesSE3.unitCircleCurve
          DG26.ProofFormalBridgesSE3.unitCircleFrame ∧
        IsClosedCurveInR3 (2 * Real.pi) DG26.ProofFormalBridgesSE3.unitCircleData ∧
        IsGloballyPeriodicCurve DG26.ProofFormalBridgesSE3.unitCircleCurve
          DG26.ProofFormalBridgesSE3.unitCircleFrame (2 * Real.pi) ∧
        IsBishopSolution DG26.ProofFormalBridgesSE3.unitCircleBishopData
          DG26.ProofFormalBridgesSE3.unitCircleCurve
          DG26.ProofFormalBridgesSE3.unitCircleFrame ∧
        IsSmoothClosedBishopCurveInR3 (2 * Real.pi)
          DG26.ProofFormalBridgesSE3.unitCircleBishopData ∧
        SpinorClosureConditions (2 * Real.pi) DG26.ProofFormalBridgesSE3.unitCircleData) ∧
      (¬ ∃ (Ps : Finset (MvPolynomial (Fin 2) ℝ)),
        ∀ p : Fin 2 → ℝ, 0 < p 0 →
          (p ∈ DG26.ProofFormalBridgesSE3.ClosedCurveLocus ↔
            ∀ P ∈ Ps, MvPolynomial.eval p P = 0))) ∧
    -- 2. Theorem 6 (Proof_Theorem6_Residual): Struve H₀ ODE, 1st-order SE(3) Bessel/Struve, infinite Fourier support
    (∀ z : ℂ,
      z * deriv (deriv DG26.TheoremStatements.struveH0) z +
        deriv DG26.TheoremStatements.struveH0 z +
        z * DG26.TheoremStatements.struveH0 z = 2 / (Real.pi : ℂ)) ∧
    (∀ α : ℝ,
      (∫ s in (0 : ℝ)..(2 * Real.pi), ∫ ξ in (0 : ℝ)..s, Real.cos (2 * α * Real.sin ξ)) =
        2 * Real.pi ^ 2 * (besselJ0 (2 * α : ℂ)).re ∧
      (∫ s in (0 : ℝ)..(2 * Real.pi), ∫ ξ in (0 : ℝ)..s, Real.sin (2 * α * Real.sin ξ)) =
        Real.pi ^ 2 * (DG26.TheoremStatements.struveH0 (2 * α : ℂ)).re ∧
      HasDerivAt (fun κ₀ : ℝ => DG26.TheoremStatements.twoParamDisp κ₀ α)
        ![0, 2 * Real.pi ^ 2 * (besselJ0 (2 * α : ℂ)).re,
             Real.pi ^ 2 * (DG26.TheoremStatements.struveH0 (2 * α : ℂ)).re] 0) ∧
    Theorem6_ResidualSE3_Statement ∧
    -- 3. Proof_CategoryA_Part1 (7 Category-A theorems)
    (∀ (n : ℕ) (α : ℝ),
      ‖DG26.TheoremStatements.besselJNat n (2 * α : ℂ)‖ ≤
        (|α| ^ n / (Nat.factorial n : ℝ)) * Real.exp (α ^ 2)) ∧
    (∀ {L : ℝ} (B : BishopCurvatureData L) (γ : ℝ → Fin 3 → ℝ) (F : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
      IsBishopSolution B γ F → BishopFrameClosed F L B.θ_B → PositionClosed γ L →
      ∀ s : ℝ, F (s + L) = F s * bishopHolonomyMatrix B.θ_B ∧ γ (s + L) = γ s) ∧
    (∀ {L : ℝ} (D : CurvatureTorsionData L)
      (γ₁ γ₂ : ℝ → Fin 3 → ℝ) (F₁ F₂ : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ s, IsSO3 (F₁ s)) →
      (∀ s, HasDerivAt F₁ (F₁ s * frenetMatrix (D.κ s) (D.τ s)) s) →
      (∀ s i, HasDerivAt (fun t => γ₁ t i) (F₁ s i 0) s) →
      (∀ s, IsSO3 (F₂ s)) →
      (∀ s, HasDerivAt F₂ (F₂ s * frenetMatrix (D.κ s) (D.τ s)) s) →
      (∀ s i, HasDerivAt (fun t => γ₂ t i) (F₂ s i 0) s) →
      ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ),
        IsSO3 Q ∧ ∀ s, F₂ s = Q * F₁ s ∧ γ₂ s = Q.mulVec (γ₁ s) + c) ∧
    (∀ (κ₀ α : ℝ) (hκ : 0 < κ₀) (a b : ℝ → ℂ),
      IsSpinorSolution (complexBishopCurvature (twoParamFamily κ₀ α hκ)) a b →
      let φ₁ : ℝ → ℂ := fun s => Complex.exp (-Complex.I * (α : ℂ) * (Real.sin s : ℂ)) * a s
      let φ₂ : ℝ → ℂ := fun s => -Complex.exp (Complex.I * (α : ℂ) * (Real.sin s : ℂ)) * starRingEnd ℂ (b s)
      (∀ s : ℝ, HasDerivAt φ₁
        (-(Complex.I / 2) * (2 * (α : ℂ) * (Real.cos s : ℂ)) * φ₁ s + ((κ₀ : ℂ) / 2) * φ₂ s) s) ∧
      (∀ s : ℝ, HasDerivAt φ₂
        (-((κ₀ : ℂ) / 2) * φ₁ s + (Complex.I / 2) * (2 * (α : ℂ) * (Real.cos s : ℂ)) * φ₂ s) s)) ∧
    (∀ {L : ℝ} (B : BishopCurvatureData L) (a b : ℝ → ℂ) (M : ℝ) (hM : 0 ≤ M),
      IsSpinorCaratheodorySolution L B.ψ a b →
      (∀ s ∈ Set.Icc 0 L, ‖B.ψ s‖ ≤ M) →
      LipschitzOnWith ⟨M / 2, by positivity⟩ a (Set.Icc 0 L) ∧
      LipschitzOnWith ⟨M / 2, by positivity⟩ b (Set.Icc 0 L) ∧
      LipschitzOnWith ⟨2 * M, by positivity⟩ (fun s => spinorTangent (a s) (b s)) (Set.Icc 0 L)) ∧
    ((∀ (κ₀ α : ℝ) (hκ : 0 < κ₀),
        DG26.ProofCategoryAPart1.totalCurvatureMoment (twoParamFamily κ₀ α hκ) = 2 * Real.pi * κ₀ ∧
        DG26.ProofCategoryAPart1.firstTorsionCosFourier (twoParamFamily κ₀ α hκ) = 2 * Real.pi * α) ∧
      (∀ P : MvPolynomial (Fin 2) ℝ, ∃ Q : MvPolynomial (Fin 2) ℝ,
        ∀ (p : Fin 2 → ℝ) (hκ : 0 < p 0),
          MvPolynomial.eval (DG26.ProofCategoryAPart1.momentFourierPair (twoParamFamily (p 0) (p 1) hκ)) P =
            MvPolynomial.eval p Q) ∧
      (¬ ∃ S : Finset (MvPolynomial (Fin 2) ℝ),
        ∀ (p : Fin 2 → ℝ) (hκ : 0 < p 0),
          p ∈ FrameClosureLocus ↔
            ∀ P ∈ S, MvPolynomial.eval (DG26.ProofCategoryAPart1.momentFourierPair (twoParamFamily (p 0) (p 1) hκ)) P = 0) ∧
      (¬ ∃ S : Finset (MvPolynomial (Fin 2) ℝ),
        ∀ (p : Fin 2 → ℝ) (hκ : 0 < p 0),
          p ∈ DG26.ProofFormalBridgesSE3.ClosedCurveLocus ↔
            ∀ P ∈ S, MvPolynomial.eval (DG26.ProofCategoryAPart1.momentFourierPair (twoParamFamily (p 0) (p 1) hκ)) P = 0)) ∧
    ((∀ α : ℝ, (besselJ0 (2 * α : ℂ)).im = 0 ∧ (DG26.TheoremStatements.struveH0 (2 * α : ℂ)).im = 0) ∧
      (∀ y : ℂ → ℂ, (∀ z : ℂ, z * deriv (deriv y) z + deriv y z + z * y z = 0) →
        DG26.TheoremStatements.struveH0 ≠ y) ∧
      (∀ (κ₀ α : ℝ) (hκ : 0 < κ₀) (γ : ℝ → Fin 3 → ℝ) (F : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
        IsFrenetSolution (twoParamFamily κ₀ α hκ) γ F →
        DG26.TheoremStatements.twoParamDisp κ₀ α = γ (2 * Real.pi) - γ 0)) ∧
    -- 4. Proof_CategoryA_Part2 (4 Category-A analytic/geometric blocks)
    Differentiable ℂ (fun p : ℂ × ℂ => floquetTrace p.1 p.2) ∧
    (¬ TangentClosed (DG26.ProofFormalBridgesSE3.circleFrame 1) Real.pi ∧
      ¬ PositionClosed (DG26.ProofFormalBridgesSE3.circleCurve 1) Real.pi ∧
      ¬ IsClosedCurveInR3 Real.pi DG26.ProofCategoryAPart2.semicircleData) ∧
    (IsFrenetSolution DG26.ProofCategoryAPart2.helixData
        DG26.ProofCategoryAPart2.helixCurve DG26.ProofCategoryAPart2.helixFrame ∧
      FrameClosed DG26.ProofCategoryAPart2.helixFrame (Real.sqrt 2 * Real.pi) ∧
      ¬ PositionClosed DG26.ProofCategoryAPart2.helixCurve (Real.sqrt 2 * Real.pi) ∧
      ¬ IsClosedCurveInR3 (Real.sqrt 2 * Real.pi) DG26.ProofCategoryAPart2.helixData) ∧
    (ContDiff ℝ (⊤ : ℕ∞) DG26.ProofCategoryAPart2.saddleCurve ∧
      (∀ t : ℝ, DG26.ProofCategoryAPart2.saddleCurve (t + 2 * Real.pi) =
        DG26.ProofCategoryAPart2.saddleCurve t) ∧
      (∀ t : ℝ, ‖deriv DG26.ProofCategoryAPart2.saddleCurve t‖ ≠ 0) ∧
      ¬ ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ ∀ t : ℝ,
        dotProduct n (DG26.ProofCategoryAPart2.saddleCurve t - DG26.ProofCategoryAPart2.saddleCurve 0) = 0) ∧
    (∀ (κ₀ α : ℝ), 0 < κ₀ →
      (DG26.TheoremStatements.twoParamB κ₀ α Real.pi).re = 0 →
      DG26.TheoremStatements.twoParamDisp κ₀ α 1 = 0) ∧
    (∀ {L : ℝ} (D : CurvatureTorsionData L)
      {γ : ℝ → Fin 3 → ℝ} {F_FS : ℝ → Matrix (Fin 3) (Fin 3) ℝ},
      IsFrenetSolution D γ F_FS →
      ∃ F_B : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
        IsBishopSolution (DG26.ProofT3Equiv.frenetToBishopData D) γ F_B) ∧
    (∀ {L : ℝ} (B : BishopCurvatureData L),
      ContDiff ℝ (⊤ : ℕ∞) B.k₁ → ContDiff ℝ (⊤ : ℕ∞) B.k₂ →
      ∃ γ F_B, IsBishopSolution B γ F_B) ∧
    (∀ (T T' U₁ U₂ : ℝ → Fin 3 → ℝ),
      (∀ s, dotProduct (T s) (T s) = 1) →
      (∀ s i, HasDerivAt (fun t => T t i) (T' s i) s) →
      (∀ s i, HasDerivAt (fun t => U₁ t i) (-(dotProduct (U₁ s) (T' s)) * T s i) s) →
      (∀ s i, HasDerivAt (fun t => U₂ t i) (-(dotProduct (U₂ s) (T' s)) * T s i) s) →
      dotProduct (U₁ 0) (T 0) = 0 →
      dotProduct (U₂ 0) (T 0) = 0 →
      (∀ s, dotProduct (U₁ s) (T s) = 0) ∧
      (∀ s, dotProduct (U₂ s) (T s) = 0) ∧
      (∀ s, dotProduct (U₁ s) (U₂ s) = dotProduct (U₁ 0) (U₂ 0))) ∧
    -- 5. Proof_CategoryB_Liouvillian (Abstract Liouvillian germ-tower obstruction + Picard-Vessiot Case 1/2 bridges)
    (∀ (κ₀ α : ℝ), 0 < κ₀ → α ≠ 0 →
      ¬ ∃ (w : ℂ → ℂ) (P Q : Polynomial ℂ), Q ≠ 0 ∧
        ∀ z : ℂ, z ≠ 0 → Q.eval z ≠ 0 →
          w z ≠ 0 ∧ DifferentiableAt ℂ w z ∧ DifferentiableAt ℂ (deriv w) z ∧
          deriv (deriv w) z = kovacicPotential (κ₀ : ℂ) (α : ℂ) z * w z ∧
          deriv w z / w z = P.eval z / Q.eval z) ∧
    (¬ ∃ (w : ℂ → ℂ) (P Q : Polynomial ℂ), Q ≠ 0 ∧
      ∀ z : ℂ, z ≠ 0 → Q.eval z ≠ 0 →
        w z ≠ 0 ∧ DifferentiableAt ℂ w z ∧ DifferentiableAt ℂ (deriv w) z ∧
        deriv (deriv w) z = bessel0Potential z * w z ∧
        deriv w z / w z = P.eval z / Q.eval z) ∧
    (∀ (κ₀ α : ℝ), 0 < κ₀ → α ≠ 0 →
      ¬ ∃ (w₁ w₂ : ℂ → ℂ) (P Q : Polynomial ℂ), Q ≠ 0 ∧
        ∀ z : ℂ, z ≠ 0 → Q.eval z ≠ 0 →
          w₁ z * w₂ z ≠ 0 ∧
          DifferentiableAt ℂ w₁ z ∧ DifferentiableAt ℂ (deriv w₁) z ∧
          DifferentiableAt ℂ w₂ z ∧ DifferentiableAt ℂ (deriv w₂) z ∧
          deriv (deriv w₁) z = kovacicPotential (κ₀ : ℂ) (α : ℂ) z * w₁ z ∧
          deriv (deriv w₂) z = kovacicPotential (κ₀ : ℂ) (α : ℂ) z * w₂ z ∧
          deriv (fun t => w₁ t * w₂ t) z / (w₁ z * w₂ z) = P.eval z / Q.eval z) ∧
    (¬ ∃ (w₁ w₂ : ℂ → ℂ) (P Q : Polynomial ℂ), Q ≠ 0 ∧
      ∀ z : ℂ, z ≠ 0 → Q.eval z ≠ 0 →
        w₁ z * w₂ z ≠ 0 ∧
        DifferentiableAt ℂ w₁ z ∧ DifferentiableAt ℂ (deriv w₁) z ∧
        DifferentiableAt ℂ w₂ z ∧ DifferentiableAt ℂ (deriv w₂) z ∧
        deriv (deriv w₁) z = bessel0Potential z * w₁ z ∧
        deriv (deriv w₂) z = bessel0Potential z * w₂ z ∧
        deriv (fun t => w₁ t * w₂ t) z / (w₁ z * w₂ z) = P.eval z / Q.eval z) ∧
    -- 6. Proof_CategoryB_MagnusSpectral (Abelian Magnus collapse, Paley-Wiener finite-gap exclusion, Delta = -2 locus)
    ((∀ s₁ s₂, DG26.ProofCategoryBMagnusSpectral.unitCircleOmegaB s₁ *
        DG26.ProofCategoryBMagnusSpectral.unitCircleOmegaB s₂ =
        DG26.ProofCategoryBMagnusSpectral.unitCircleOmegaB s₂ *
        DG26.ProofCategoryBMagnusSpectral.unitCircleOmegaB s₁) ∧
      ((∫ _ in (0 : ℝ)..(2 * Real.pi), DG26.ProofCategoryBMagnusSpectral.bishopMatrixOpNorm 1 0) = 2 * Real.pi ∧
        Real.pi < (∫ _ in (0 : ℝ)..(2 * Real.pi), DG26.ProofCategoryBMagnusSpectral.bishopMatrixOpNorm 1 0)) ∧
      NormedSpace.exp ℝ (DG26.ProofCategoryBMagnusSpectral.magnusOmega1 (2 * Real.pi)) = 1) ∧
    ((∀ α : ℝ, α ≠ 0 → ¬ ∃ c : ℝ, ∀ s : ℝ, 2 * α * Real.cos s = c) ∧
      (∀ (c : ℤ → ℂ),
        (∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧
          ∀ n : ℤ, ‖c n‖ ≤ C * (A ^ n.natAbs / (Nat.factorial n.natAbs : ℝ))) →
        let f : ℂ → ℂ := fun z => ∑' n : ℤ, c n * Complex.exp (Complex.I * (n : ℂ) * z)
        Differentiable ℂ f ∧
        ∀ z₀ : ℂ, ¬ Filter.Tendsto (fun z => ‖f z‖) (nhdsWithin z₀ {z₀}ᶜ) Filter.atTop) ∧
      (∀ (κ₀ α : ℝ),
        let g : ℂ → ℂ := fun z => (κ₀ : ℂ) * Complex.exp (2 * Complex.I * (α : ℂ) * Complex.sin z)
        Differentiable ℂ g ∧
        ∀ z₀ : ℂ, ¬ Filter.Tendsto (fun z => ‖g z‖) (nhdsWithin z₀ {z₀}ᶜ) Filter.atTop)) ∧
    (∀ (κ₀ α : ℝ), 0 < κ₀ →
      (floquetTrace (κ₀ : ℂ) (α : ℂ) = -2 ↔
        DG26.TheoremStatements.twoParamA κ₀ α Real.pi = 0 ∧
        (DG26.TheoremStatements.twoParamB κ₀ α Real.pi).im = 0 ∧
        |(DG26.TheoremStatements.twoParamB κ₀ α Real.pi).re| = 1)) ∧
    -- 7. Proof_CategoryB_PicardVessiot (SL2(C) perfect & non-solvable; plus #print axioms on Galois invariants)
    (commutator (Matrix.SpecialLinearGroup (Fin 2) ℂ) = ⊤ ∧
      ¬ IsSolvable (Matrix.SpecialLinearGroup (Fin 2) ℂ)) ∧
    -- 8. Proof_CategoryB_MagnusConvergence (SO(3) cut-locus avoidance under ∫‖Ω‖₂ < π)
    (∀ {L : ℝ}, 0 < L →
      ∀ {F Ω : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {κ : ℝ → ℝ},
      F 0 = 1 →
      (∀ s ∈ Set.Icc 0 L, IsSO3 (F s)) →
      (∀ s ∈ Set.Icc 0 L, HasDerivAt F (F s * Ω s) s) →
      ContinuousOn κ (Set.Icc 0 L) →
      (∀ s ∈ Set.Icc 0 L, ∀ w : Fin 3 → ℝ,
        Real.sqrt (dotProduct ((Ω s).mulVec w) ((Ω s).mulVec w)) ≤
          κ s * Real.sqrt (dotProduct w w)) →
      (∫ s in (0 : ℝ)..L, κ s) < Real.pi →
      ∀ {v : Fin 3 → ℝ}, dotProduct v v = 1 → (F L).mulVec v ≠ -v) ∧
    -- 9. Proof_CategoryB_MagnusPi (Optimal radius π Rodrigues logarithm on SO(3))
    (∀ {L : ℝ}, 0 < L →
      ∀ {F Ω : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {κ : ℝ → ℝ},
      F 0 = 1 →
      (∀ s ∈ Set.Icc 0 L, IsSO3 (F s)) →
      (∀ s ∈ Set.Icc 0 L, HasDerivAt F (F s * Ω s) s) →
      ContinuousOn κ (Set.Icc 0 L) →
      (∀ s ∈ Set.Icc 0 L, ∀ w : Fin 3 → ℝ,
        Real.sqrt (dotProduct ((Ω s).mulVec w) ((Ω s).mulVec w)) ≤
          κ s * Real.sqrt (dotProduct w w)) →
      (∫ s in (0 : ℝ)..L, κ s) < Real.pi →
      ∃ Ω_mag : Matrix (Fin 3) (Fin 3) ℝ,
        Ω_mag.transpose = -Ω_mag ∧
        Real.sqrt (Ω_mag 1 0 ^ 2 + Ω_mag 2 0 ^ 2 + Ω_mag 2 1 ^ 2) < Real.pi ∧
        NormedSpace.exp ℝ Ω_mag = F L) ∧
    -- 10. Proof_CategoryB_KovacicStructure (Kovacic subgroup dichotomy + Liouville elliptic g=1 exclusion)
    ((∀ G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ),
        (DG26.ProofCategoryBKovacicStructure.IsBorelConjugate G ∨
          DG26.ProofCategoryBKovacicStructure.IsDihedralConjugate G ∨
          DG26.ProofCategoryBKovacicStructure.IsFiniteSubgroup G ∨ G = ⊤) →
        ¬ DG26.ProofCategoryBKovacicStructure.IsBorelConjugate G →
        ¬ DG26.ProofCategoryBKovacicStructure.IsDihedralConjugate G →
        ¬ DG26.ProofCategoryBKovacicStructure.IsFiniteSubgroup G →
        G = ⊤ ∧ ¬ IsSolvable G) ∧
      (∀ (κ₀ α : ℝ), κ₀ ≠ 0 → α ≠ 0 →
        let g : ℂ → ℂ := fun z => (κ₀ : ℂ) * Complex.exp (2 * Complex.I * (α : ℂ) * Complex.sin z)
        ¬ ∃ ω₁ ω₂ : ℂ, ω₁.re * ω₂.im - ω₁.im * ω₂.re ≠ 0 ∧
          (∀ z : ℂ, g (z + ω₁) = g z) ∧ (∀ z : ℂ, g (z + ω₂) = g z))) ∧
    -- 11. Proof_CategoryB_SL2Classification (Complete classification of Lie subalgebras of sl2(C))
    (∀ L : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ),
      (∀ X ∈ L, X.trace = 0) →
      (∀ X ∈ L, ∀ Y ∈ L, DG26.ProofCategoryBSL2Classification.lieBracket X Y ∈ L) →
      L = ⊥ ∨
      (∃ P : Matrix.SpecialLinearGroup (Fin 2) ℂ, ∀ X ∈ L,
        ((P : Matrix (Fin 2) (Fin 2) ℂ) * X * (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) 1 0 = 0) ∨
      (∃ X ∈ L, X ≠ 0 ∧ X.det ≠ 0 ∧ (∀ Y ∈ L, ∃ c : ℂ, Y = c • X) ∧
        DG26.ProofCategoryBKovacicStructure.IsDihedralConjugate
          (DG26.ProofCategoryBSL2Classification.normalizer1D X)) ∨
      (∀ Y : Matrix (Fin 2) (Fin 2) ℂ, Y.trace = 0 → Y ∈ L)) ∧
    -- 12. Proof_CategoryB_FiniteGapObstruction (Infinite linear independence, constant-coeff linear ODEs, g=0 & g=1 NLS)
    ((∀ (κ₀ α : ℝ), κ₀ ≠ 0 → α ≠ 0 →
        (∀ s : ℝ, ‖DG26.ProofCategoryBFiniteGapObstruction.twoParamPsi κ₀ α s‖ = |κ₀|) ∧
        ∀ (N : ℕ) (c : Fin (N + 1) → ℂ),
          c ⟨N, Nat.lt_succ_self N⟩ ≠ 0 →
          ¬ ∀ s : ℝ, ∑ k : Fin (N + 1), c k *
            iteratedDeriv k.1 (DG26.ProofCategoryBFiniteGapObstruction.twoParamPsi κ₀ α) s = 0) ∧
      (∀ (κ₀ α : ℝ), κ₀ ≠ 0 → α ≠ 0 →
        ¬ ∃ c : ℂ, ∀ s : ℝ,
          deriv (DG26.ProofCategoryBFiniteGapObstruction.twoParamPsi κ₀ α) s =
            c * DG26.ProofCategoryBFiniteGapObstruction.twoParamPsi κ₀ α s) ∧
      (∀ (κ₀ α : ℝ), κ₀ ≠ 0 → α ≠ 0 →
        ¬ ∃ c₁ c₂ c₃ : ℂ, ∀ s : ℝ,
          iteratedDeriv 2 (DG26.ProofCategoryBFiniteGapObstruction.twoParamPsi κ₀ α) s +
          c₁ * deriv (DG26.ProofCategoryBFiniteGapObstruction.twoParamPsi κ₀ α) s +
          c₂ * DG26.ProofCategoryBFiniteGapObstruction.twoParamPsi κ₀ α s +
          c₃ * ((‖DG26.ProofCategoryBFiniteGapObstruction.twoParamPsi κ₀ α s‖ ^ 2 : ℝ) : ℂ) *
            DG26.ProofCategoryBFiniteGapObstruction.twoParamPsi κ₀ α s = 0)) ∧
    -- 13. Proof_CategoryB_PicardVessiotExistence (Disconnected normalizer Kovacic bridge & trig non-rationality)
    ((∀ (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
        (L : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ)),
        (∀ X ∈ L, X.trace = 0) →
        (∀ X ∈ L, ∀ Y ∈ L, DG26.ProofCategoryBSL2Classification.lieBracket X Y ∈ L) →
        (∀ g ∈ G, ∀ X ∈ L, (g : Matrix (Fin 2) (Fin 2) ℂ) * X * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ ∈ L) →
        L ≠ ⊥ →
        (¬ ∀ Y : Matrix (Fin 2) (Fin 2) ℂ, Y.trace = 0 → Y ∈ L) →
        (DG26.ProofCategoryBKovacicStructure.IsBorelConjugate G ∨
          DG26.ProofCategoryBKovacicStructure.IsDihedralConjugate G) ∧ IsSolvable G) ∧
      (∀ (κ₀ α : ℝ), κ₀ ≠ 0 → α ≠ 0 →
        ¬ ∃ (P Q : Polynomial ℂ),
          (∀ s : ℝ, Q.eval (Complex.exp (Complex.I * (s : ℂ))) ≠ 0) ∧
          (∀ s : ℝ, DG26.ProofCategoryBFiniteGapObstruction.twoParamPsi κ₀ α s =
            P.eval (Complex.exp (Complex.I * (s : ℂ))) /
              Q.eval (Complex.exp (Complex.I * (s : ℂ)))))) ∧
    -- 14. Quantitative & structural Appendix B theorems directly inside the master conjunction
    ((∀ (α : ℝ), α ≠ 0 → ∀ n : ℕ, 2 * α ^ 2 ≤ (n : ℝ) →
        DG26.TheoremStatements.besselJNat n (2 * α) ≠ 0) ∧
      (∀ (k₁ k₂ : ℝ),
        (∀ v : Fin 3 → ℝ,
          Real.sqrt (∑ i : Fin 3, ((bishopMatrix k₁ k₂).mulVec v i) ^ 2) ≤
            DG26.ProofCategoryBMagnusSpectral.bishopMatrixOpNorm k₁ k₂ *
              Real.sqrt (∑ i : Fin 3, (v i) ^ 2)) ∧
        Real.sqrt (∑ i : Fin 3, ((bishopMatrix k₁ k₂).mulVec ![1, 0, 0] i) ^ 2) =
          DG26.ProofCategoryBMagnusSpectral.bishopMatrixOpNorm k₁ k₂) ∧
      (∀ (I : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ)),
        (∀ X ∈ I, X.trace = 0) →
        (∀ X ∈ I, ∀ Y : Matrix (Fin 2) (Fin 2) ℂ, Y.trace = 0 →
          DG26.ProofCategoryBSL2Classification.lieBracket X Y ∈ I) →
        (∃ X ∈ I, X ≠ 0) → ∀ Y : Matrix (Fin 2) (Fin 2) ℂ, Y.trace = 0 → Y ∈ I) ∧
      (∀ (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)),
        DG26.ProofCategoryBKovacicStructure.IsBorelConjugate G → IsSolvable G) ∧
      (∀ (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)),
        DG26.ProofCategoryBKovacicStructure.IsDihedralConjugate G → IsSolvable G) ∧
      (∀ (f : ℂ → ℂ),
        Differentiable ℂ f →
        ∀ (ω₁ ω₂ : ℂ),
        ω₁.re * ω₂.im - ω₁.im * ω₂.re ≠ 0 →
        (∀ z : ℂ, f (z + ω₁) = f z) →
        (∀ z : ℂ, f (z + ω₂) = f z) →
        ∀ z : ℂ, f z = f 0) ∧
      (∀ {Ω : Matrix (Fin 3) (Fin 3) ℝ}, Ω.transpose = -Ω →
        let θ := Real.sqrt (Ω 1 0 ^ 2 + Ω 2 0 ^ 2 + Ω 2 1 ^ 2)
        (θ = 0 → Ω = 0 ∧ NormedSpace.exp ℝ Ω = 1) ∧
        (θ ≠ 0 →
          NormedSpace.exp ℝ Ω =
            1 + (Real.sin θ / θ) • Ω + ((1 - Real.cos θ) / θ ^ 2) • (Ω * Ω))) ∧
      (∀ (L : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ)),
        (∀ X ∈ L, X.trace = 0) →
        (∀ X ∈ L, ∀ Y ∈ L, DG26.ProofCategoryBSL2Classification.lieBracket X Y ∈ L) →
        Module.finrank ℂ L = 2 →
        ∃ P : Matrix.SpecialLinearGroup (Fin 2) ℂ, ∀ X ∈ L,
          ((P : Matrix (Fin 2) (Fin 2) ℂ) * X * (P : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) 1 0 = 0) ∧
      (∀ (κ₀ α : ℝ), κ₀ ≠ 0 → α ≠ 0 →
        ∀ (N : ℕ) (c : Fin (N + 1) → ℂ),
          (∀ s : ℝ, ∑ k : Fin (N + 1), c k *
            iteratedDeriv k.1 (DG26.ProofCategoryBFiniteGapObstruction.twoParamPsi κ₀ α) s = 0) →
          ∀ k : Fin (N + 1), c k = 0) ∧
      (∀ (z : ℂ), z ≠ 0 → besselJ0 z ≠ 0 →
        let ω : ℂ → ℂ := fun ζ => 1 / (2 * ζ) + deriv besselJ0 ζ / besselJ0 ζ
        deriv ω z + (ω z) ^ 2 = bessel0Potential z) ∧
      (∀ (κ₀ α : ℂ) (Φ₁ Φ₂ : ℂ → ℂ),
        (∀ ζ : ℂ, HasDerivAt Φ₁
          (-(Complex.I / 2) * (2 * α * Complex.cos ζ) * Φ₁ ζ + (κ₀ / 2) * Φ₂ ζ) ζ) →
        (∀ ζ : ℂ, HasDerivAt Φ₂
          (-(κ₀ / 2) * Φ₁ ζ + (Complex.I / 2) * (2 * α * Complex.cos ζ) * Φ₂ ζ) ζ) →
        ∀ (z : ℂ), z ∈ Complex.slitPlane →
          let w : ℂ → ℂ := fun ζ => Complex.exp (Complex.log ζ / 2) * Φ₁ (-Complex.I * Complex.log ζ)
          deriv (deriv w) z = kovacicPotential κ₀ α z * w z) ∧
      (∀ (z : ℂ), z ∈ Complex.slitPlane →
        let w : ℂ → ℂ := fun ζ => Complex.exp (Complex.log ζ / 2) * besselJ0 ζ
        deriv (deriv w) z = bessel0Potential z * w z) ∧
      (∀ (ψ : ℂ),
        (∀ v : Fin 2 → ℂ,
          Real.sqrt (∑ i : Fin 2, ‖(DG26.ProofCategoryBMagnusSpectral.su2BishopMatrix ψ).mulVec v i‖ ^ 2) =
            (‖ψ‖ / 2) * Real.sqrt (∑ i : Fin 2, ‖v i‖ ^ 2)) ∧
        Real.sqrt (∑ i : Fin 2, ‖(DG26.ProofCategoryBMagnusSpectral.su2BishopMatrix ψ).mulVec ![1, 0] i‖ ^ 2) =
          ‖ψ‖ / 2) ∧
      ((∫ _ in (0 : ℝ)..(2 * Real.pi), ‖(1 : ℂ)‖ / 2) = Real.pi) ∧
      (∀ (ψ a b : ℝ → ℂ), IsSpinorSolution ψ a b → ∀ (s : ℝ) (i j : Fin 2),
        HasDerivAt (fun t => su2Matrix (a t) (b t) i j)
          ((su2Matrix (a s) (b s) * DG26.ProofCategoryBMagnusSpectral.su2BishopMatrix (ψ s)) i j) s) ∧
      (∀ (L : ℝ) (B : BishopCurvatureData L) (γ : ℝ → Fin 3 → ℝ)
        (F : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
        ContDiff ℝ 2 γ → IsBishopSolution B γ F → PositionClosed γ L →
        BishopFrameClosed F L B.θ_B → Real.pi ≤ ∫ s in (0 : ℝ)..L, ‖B.ψ s‖ / 2) ∧
      (¬ DG26.ProofCategoryBKovacicStructure.IsBorelConjugate
          (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) ∧
        ¬ DG26.ProofCategoryBKovacicStructure.IsDihedralConjugate
          (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) ∧
        ¬ DG26.ProofCategoryBKovacicStructure.IsFiniteSubgroup
          (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))) ∧
      (DG26.ProofCategoryBLiouvillian.entireDiffRing.D
          DG26.ProofCategoryBLiouvillian.entireId = 1) ∧
      (∀ (κ₀ α : ℝ), 0 < κ₀ → floquetTrace (κ₀ : ℂ) (α : ℂ) = 2 →
        DG26.TheoremStatements.twoParamDisp κ₀ α 1 = 0)) ∧
    -- 15. Universe-0 instantiations of all 9 polymorphic Category-B theorems
    ((∀ {R : Type} [CommRing R]
        (D : DG26.ProofCategoryBLiouvillian.DifferentialRing R) (I : Ideal R),
        I ≠ ⊤ → DG26.ProofCategoryBPicardVessiotExistence.IsDiffIdeal D I →
        ∃ 𝔪, I ≤ 𝔪 ∧ 𝔪 ≠ ⊤ ∧ DG26.ProofCategoryBPicardVessiotExistence.IsDiffIdeal D 𝔪 ∧
          ∀ (J : Ideal R), 𝔪 ≤ J → J ≠ ⊤ →
            DG26.ProofCategoryBPicardVessiotExistence.IsDiffIdeal D J → J = 𝔪) ∧
      (∀ {R : Type} [CommRing R]
        (D : DG26.ProofCategoryBLiouvillian.DifferentialRing R) (𝔪 : Ideal R),
        𝔪 ≠ ⊤ → ∀ (h𝔪_diff : DG26.ProofCategoryBPicardVessiotExistence.IsDiffIdeal D 𝔪),
        (∀ (J : Ideal R), 𝔪 ≤ J → J ≠ ⊤ →
          DG26.ProofCategoryBPicardVessiotExistence.IsDiffIdeal D J → J = 𝔪) →
        (∀ (J : Ideal (R ⧸ 𝔪)),
          DG26.ProofCategoryBPicardVessiotExistence.IsDiffIdeal
            (DG26.ProofCategoryBPicardVessiotExistence.quotientDiffRing D 𝔪 h𝔪_diff) J →
          J = ⊥ ∨ J = ⊤) ∧
        ∀ (c : R ⧸ 𝔪),
          (DG26.ProofCategoryBPicardVessiotExistence.quotientDiffRing D 𝔪 h𝔪_diff).D c = 0 →
          c ≠ 0 → IsUnit c) ∧
      (∀ {E : Type} [CommRing E] [IsDomain E]
        (D : DG26.ProofCategoryBLiouvillian.DifferentialRing E)
        (σ : DG26.ProofCategoryBPicardVessiot.DiffAut E D) {r w₁ w₂ a b c d : E},
        D.D (D.D w₁) = r * w₁ → D.D (D.D w₂) = r * w₂ →
        (∀ x : E, D.D x = 0 → σ.toRingEquiv x = x) →
        DG26.ProofCategoryBPicardVessiot.wronskian D w₁ w₂ ≠ 0 →
        D.D a = 0 → D.D b = 0 → D.D c = 0 → D.D d = 0 →
        σ.toRingEquiv w₁ = a * w₁ + b * w₂ →
        σ.toRingEquiv w₂ = c * w₁ + d * w₂ →
        a * d - b * c = 1) ∧
      (∀ {E : Type} [Field E]
        (D : DG26.ProofCategoryBLiouvillian.DifferentialRing E)
        (σ : DG26.ProofCategoryBPicardVessiot.DiffAut E D) {w₁ c : E},
        σ.toRingEquiv w₁ = c * w₁ → D.D c = 0 → c ≠ 0 → w₁ ≠ 0 →
        σ.toRingEquiv (D.D w₁ / w₁) = D.D w₁ / w₁) ∧
      (∀ {E : Type} [Field E]
        (D : DG26.ProofCategoryBLiouvillian.DifferentialRing E)
        (σ : DG26.ProofCategoryBPicardVessiot.DiffAut E D) {w₁ w₂ c : E},
        w₁ ≠ 0 → w₂ ≠ 0 → c ≠ 0 →
        ((σ.toRingEquiv w₁ = c * w₁ ∧ σ.toRingEquiv w₂ = c⁻¹ * w₂) ∨
          (σ.toRingEquiv w₁ = c * w₂ ∧ σ.toRingEquiv w₂ = -c⁻¹ * w₁)) →
        σ.toRingEquiv ((w₁ * w₂) ^ 2) = (w₁ * w₂) ^ 2 ∧
          σ.toRingEquiv (D.D (w₁ * w₂) / (w₁ * w₂)) = D.D (w₁ * w₂) / (w₁ * w₂)) ∧
      (∀ {G : Type} {E : Type} [Group G] [Fintype G] [CommRing E]
        (act : G →* E ≃+* E) (w : E),
        let P := ∏ σ, (Polynomial.X - Polynomial.C ((act σ) w))
        Polynomial.eval w P = 0 ∧ P.Monic ∧
          ∀ (τ : G) (n : ℕ), (act τ) (P.coeff n) = P.coeff n) ∧
      (∀ {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {U : A} {M : ℝ},
        M < Real.log 2 → ‖U - 1‖ ≤ Real.exp M - 1 →
        ‖U - 1‖ < 1 ∧
        (Summable fun m : ℕ => ‖((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ)) • (U - 1) ^ (m + 1)‖) ∧
        (Summable fun m : ℕ => ((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ)) • (U - 1) ^ (m + 1)) ∧
        NormedSpace.exp ℝ (DG26.ProofCategoryBMagnusConvergence.magnusLog U) = U) ∧
      (∀ {R : Type} {S : Type} [CommRing R] [CommRing S] [IsDomain S]
        (K : Subring R) (K_S : Subring S)
        (Dk Da : DG26.ProofCategoryBLiouvillian.DifferentialRing R)
        (DS : DG26.ProofCategoryBLiouvillian.DifferentialRing S) (eval0 : R →+* S),
        (∀ x : R, Dk.D (Da.D x) = Da.D (Dk.D x)) →
        (∀ x : R, eval0 (Da.D x) = DS.D (eval0 x)) →
        (∀ x ∈ K, Dk.D x ∈ K) → (∀ x ∈ K, eval0 x ∈ K_S) →
        ∀ {Δ : R},
          ¬DG26.ProofCategoryBLiouvillian.IsLiouvillianOver K_S DS.D (eval0 (Dk.D (Dk.D Δ))) →
          ¬DG26.ProofCategoryBLiouvillian.IsRegularLiouvillianOver K Dk Da eval0 Δ) ∧
      (∀ {R : Type} [CommRing R]
        (K : Subring R) (K_S : Subring DG26.ProofCategoryBLiouvillian.EntireFun)
        (Dk Da : DG26.ProofCategoryBLiouvillian.DifferentialRing R)
        (eval0 : R →+* DG26.ProofCategoryBLiouvillian.EntireFun),
        (∀ x : R, Dk.D (Da.D x) = Da.D (Dk.D x)) →
        (∀ x : R, eval0 (Da.D x) = DG26.ProofCategoryBLiouvillian.entireDiffRing.D (eval0 x)) →
        (∀ x ∈ K, Dk.D x ∈ K) → (∀ x ∈ K, eval0 x ∈ K_S) →
        ∀ {Δ : R},
          ((eval0 (Dk.D (Dk.D Δ))).val = fun α => iteratedDeriv 2 (fun κ₀ => floquetTrace κ₀ α) 0) →
          (¬DG26.ProofCategoryBLiouvillian.IsLiouvillianOver K_S
            DG26.ProofCategoryBLiouvillian.entireDiffRing.D
            DG26.ProofCategoryBLiouvillian.besselJ0SqEntire) →
          ¬DG26.ProofCategoryBLiouvillian.IsRegularLiouvillianOver K Dk Da eval0 Δ)) :=
  ⟨dg26_all_statements_and_bridges_proved,
   DG26.TheoremStatements.struveH0_satisfies_inhom_bessel_ode,
   fun α =>
     ⟨DG26.ProofTheorem6Residual.se3_first_order_y α,
      DG26.ProofTheorem6Residual.se3_first_order_z α,
      DG26.ProofTheorem6Residual.theorem6_se3_first_order_bessel_struve α⟩,
   theorem6_full,
   DG26.ProofCategoryAPart1.besselJNat_superexp_bound,
   @DG26.ProofCategoryAPart1.bishop_global_periodicity,
   @DG26.ProofCategoryAPart1.frenet_global_uniqueness_SE3,
   DG26.ProofCategoryAPart1.twoParam_spinor_gauge_bridge,
   @DG26.ProofCategoryAPart1.spinor_caratheodory_C11_of_bounded,
   DG26.ProofCategoryAPart1.moments_fourier_non_algebraic,
   DG26.ProofCategoryAPart1.theorem6_final_bridges,
   DG26.ProofCategoryAPart2.floquetTrace_jointly_differentiable,
   DG26.ProofCategoryAPart2.witness_N1_semicircle_not_closed,
   DG26.ProofCategoryAPart2.witness_N3_helix_level2_not_level3,
   DG26.ProofCategoryAPart2.witness_C2_saddle_closed_nonplanar,
   DG26.ProofCategoryAPart2.twoParamDisp_y_eq_zero_on_Delta_two,
   @DG26.ProofCategoryAPart2.bishop_frame_exists_of_frenet,
   @DG26.ProofCategoryAPart2.bishop_solution_exists_of_smooth,
   DG26.ProofCategoryAPart2.parallel_transport_preserves_orthonormality,
   DG26.ProofCategoryBLiouvillian.theorem1_no_rational_logDeriv_solution,
   DG26.ProofCategoryBLiouvillian.theorem5_no_rational_logDeriv_solution,
   DG26.ProofCategoryBLiouvillian.theorem1_no_rational_sym2_logDeriv,
   DG26.ProofCategoryBLiouvillian.theorem5_no_rational_sym2_logDeriv,
   ⟨DG26.ProofCategoryBMagnusSpectral.unitCircleOmegaB_comm,
    DG26.ProofCategoryBMagnusSpectral.unitCircle_magnus_norm_exceeds_pi,
    DG26.ProofCategoryBMagnusSpectral.unitCircle_magnus_exact_order1⟩,
   ⟨DG26.ProofCategoryBMagnusSpectral.twoParam_torsion_not_constant,
    DG26.ProofCategoryBMagnusSpectral.superexp_fourier_entire_no_poles,
    DG26.ProofCategoryBMagnusSpectral.twoParam_potential_entire_no_poles⟩,
   DG26.ProofCategoryBMagnusSpectral.twoParam_Delta_neg_two_iff,
   ⟨DG26.ProofCategoryBPicardVessiot.SL2C_perfect,
    DG26.ProofCategoryBPicardVessiot.SL2C_not_solvable⟩,
   @DG26.ProofCategoryBMagnusConvergence.so3_no_neg_one_eigenvalue_of_norm_lt_pi,
   @DG26.ProofCategoryBMagnusPi.so3_magnus_log_exists_of_norm_lt_pi,
   ⟨DG26.ProofCategoryBKovacicStructure.kovacic_dichotomy_bridge,
    DG26.ProofCategoryBKovacicStructure.twoParam_potential_not_elliptic⟩,
   DG26.ProofCategoryBSL2Classification.sl2C_lie_subalgebra_classification,
   ⟨DG26.ProofCategoryBFiniteGapObstruction.twoParam_psi_no_const_coeff_linear_ode,
    DG26.ProofCategoryBFiniteGapObstruction.twoParam_psi_not_genus0,
    DG26.ProofCategoryBFiniteGapObstruction.twoParam_psi_not_genus1_NLS⟩,
   ⟨DG26.ProofCategoryBPicardVessiotExistence.sl2C_disconnected_normalizer_kovacic_bridge,
    DG26.ProofCategoryBPicardVessiotExistence.twoParam_psi_not_trig_rational⟩,
   ⟨DG26.TheoremStatements.besselJNat_ne_zero_of_large,
    DG26.ProofCategoryBMagnusSpectral.bishopMatrixOpNorm_spec,
    DG26.ProofCategoryBSL2Classification.sl2C_simple,
    DG26.ProofCategoryBKovacicStructure.borel_is_solvable,
    DG26.ProofCategoryBKovacicStructure.dihedral_is_solvable,
    DG26.ProofCategoryBKovacicStructure.entire_doubly_periodic_is_const,
    @DG26.ProofCategoryBMagnusPi.rodrigues_exp_eq,
    DG26.ProofCategoryBSL2Classification.sl2C_2d_is_borel,
    DG26.ProofCategoryBFiniteGapObstruction.twoParam_psi_linearIndependent_derivs,
    DG26.ProofFormalBridgesSE3.besselJ0_logDeriv_riccati,
    DG26.ProofFormalBridgesSE3.twoParam_spinor_to_kovacicPotential_slitPlane,
    DG26.ProofFormalBridgesSE3.besselJ0_to_bessel0Potential_slitPlane,
    DG26.ProofCategoryBMagnusSpectral.su2BishopMatrix_opNorm_spec,
    DG26.ProofCategoryBMagnusSpectral.unitCircle_su2_magnus_norm_eq_pi,
    DG26.ProofCategoryBMagnusSpectral.su2BishopMatrix_spinor_ode,
    DG26.ProofCategoryBMagnusSpectral.su2BishopMatrix_fenchel_ge_pi,
    DG26.ProofCategoryBKovacicStructure.SL2C_not_borel_dihedral_finite,
    DG26.ProofCategoryBLiouvillian.entireDiffRing_deriv_id,
    DG26.ProofCategoryAPart2.twoParamDisp_y_eq_zero_of_floquetTrace_eq_two⟩,
   ⟨@DG26.ProofCategoryBPicardVessiotExistence.exists_maximal_diffIdeal,
    @DG26.ProofCategoryBPicardVessiotExistence.quotient_simple_diffRing_constants_isUnit,
    @DG26.ProofCategoryBPicardVessiot.diffGal_det_eq_one,
    @DG26.ProofCategoryBPicardVessiot.borel_fixes_logDeriv,
    @DG26.ProofCategoryBPicardVessiot.dihedral_fixes_sym2_logDeriv,
    @DG26.ProofCategoryBPicardVessiot.finite_galois_implies_algebraic,
    @DG26.ProofCategoryBMagnusConvergence.magnus_log_converges_of_norm_lt_log2,
    @DG26.ProofCategoryBLiouvillian.theorem5_germ_tower_obstruction,
    @DG26.ProofCategoryBLiouvillian.theorem5_floquetTrace_germ_tower_obstruction⟩⟩

#print axioms DG26.ProofCategoryBPicardVessiotExistence.exists_maximal_diffIdeal
#print axioms DG26.ProofCategoryBPicardVessiotExistence.quotient_simple_diffRing_constants_isUnit

#print axioms DG26.ProofCategoryBSL2Classification.sl2C_simple
#print axioms DG26.ProofCategoryBSL2Classification.sl2C_2d_is_borel
#print axioms DG26.ProofCategoryBFiniteGapObstruction.twoParam_psi_linearIndependent_derivs

#print axioms DG26.ProofCategoryBMagnusPi.rodrigues_exp_eq
#print axioms DG26.ProofCategoryBKovacicStructure.borel_is_solvable
#print axioms DG26.ProofCategoryBKovacicStructure.dihedral_is_solvable
#print axioms DG26.ProofCategoryBKovacicStructure.entire_doubly_periodic_is_const

#print axioms DG26.ProofCategoryBPicardVessiot.diffGal_det_eq_one
#print axioms DG26.ProofCategoryBPicardVessiot.borel_fixes_logDeriv
#print axioms DG26.ProofCategoryBPicardVessiot.dihedral_fixes_sym2_logDeriv
#print axioms DG26.ProofCategoryBPicardVessiot.finite_galois_implies_algebraic
#print axioms DG26.ProofCategoryBMagnusConvergence.magnus_log_converges_of_norm_lt_log2

#print axioms DG26.ProofCategoryBLiouvillian.theorem5_germ_tower_obstruction
#print axioms DG26.ProofCategoryBLiouvillian.theorem5_floquetTrace_germ_tower_obstruction

#print axioms DG26.ProofCategoryAPart1.struveH0_not_in_homog_bessel_kernel
#print axioms DG26.ProofCategoryAPart1.twoParamDisp_eq_frenet_displacement
#print axioms DG26.ProofCategoryAPart2.osgood_differentiable_prod

#print axioms DG26.ProofCategoryAPart1.twoParam_spinor_gauge_second_order
#print axioms DG26.ProofCategoryBPicardVessiotExistence.twoParam_psi_not_trig_poly

#print axioms DG26.ProofTheorem6Residual.theorem6_infinite_fourier_support
#print axioms theorem6_full
#print axioms dg26_all_with_theorem6_residual_proved

end DG26.MainProof
