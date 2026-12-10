import TheoremStatements
import Proof_T4_Axis
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Proof of Theorem 4 Analyticity on `ℂ²` and Global Exponential Bound (DG-26)

Proves:
1. `theorem4_diff_k0`: for every `α : ℂ`, `κ₀ ↦ floquetTrace κ₀ α` is entire (`Differentiable ℂ`).
2. `theorem4_diff_alpha`: for every `κ₀ : ℂ`, `α ↦ floquetTrace κ₀ α` is entire (`Differentiable ℂ`).
3. `theorem4_exp_bound`: global exponential-type bound
   `‖floquetTrace κ₀ α‖ ≤ 2 * Real.exp (Real.pi * ‖κ₀‖ + 4 * ‖α‖)` for all `κ₀ α : ℂ`.

Directly targets the immutable `TheoremStatements.lean` (`Statements/`) with zero `sorry`, zero `admit`,
zero custom `axiom`, zero `grind`, and zero `native_decide`.
-/

namespace DG26.ProofT4Analytic

open DG26.TheoremStatements
open DG26.ProofT4Axis
open MeasureTheory

-- ============================================================================
-- Section 1: Common Helpers & Part 1 (`theorem4_diff_k0`)
-- ============================================================================

private lemma continuous_twoParam (κ₀ α : ℂ) : Continuous (twoParamBishopCurvature κ₀ α) := by
  rw [twoParamBishopCurvature_eq_mul]
  exact continuous_const.mul (continuous_eCurv α)

private lemma norm_twoParam_le (κ₀ α : ℂ) (t : ℝ) :
    ‖twoParamBishopCurvature κ₀ α t‖ ≤ ‖κ₀‖ * Real.exp (2 * ‖α‖) := by
  rw [twoParamBishopCurvature_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_eCurv_le α t) (norm_nonneg _)

private lemma norm_cI_mul_pow_le (α : ℂ) (r : ℝ) (hr : 0 ≤ r) (m : ℕ) :
    ‖cI α m‖ * r ^ (2 * m) ≤ Real.exp (Real.exp (2 * ‖α‖) * Real.pi * r) := by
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
  have hhasSum : HasSum (fun n : ℕ => (M * Real.pi * r) ^ n / (Nat.factorial n : ℝ))
      (Real.exp (M * Real.pi * r)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ (M * Real.pi * r)
  have hterm : (M * Real.pi * r) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) ≤
      Real.exp (M * Real.pi * r) := by
    refine le_hasSum hhasSum (2 * m) ?_
    intro k _
    have hMpr : 0 ≤ M * Real.pi * r := by positivity
    positivity
  calc ‖cI α m‖ * r ^ (2 * m)
      ≤ ((M * Real.pi) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) * r ^ (2 * m) := by
        exact mul_le_mul_of_nonneg_right hb (pow_nonneg hr _)
    _ = (M * Real.pi * r) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) := by
        rw [mul_pow]
        ring
    _ ≤ Real.exp (M * Real.pi * r) := hterm

private lemma hasFPowerSeriesOnBall_floquetTrace_of_radius (α : ℂ) {r : ℝ} (hr : 0 < r) :
    HasFPowerSeriesOnBall (fun κ₀ : ℂ => floquetTrace κ₀ α)
      (FormalMultilinearSeries.ofScalars ℂ (traceCoeff α)) 0 (ENNReal.ofReal r) where
  r_le := by
    refine FormalMultilinearSeries.le_radius_of_bound_nnreal _
      (Real.toNNReal (2 * Real.exp (Real.exp (2 * ‖α‖) * Real.pi * r))) ?_
    intro n
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal r (le_of_lt hr), Real.coe_toNNReal (2 * Real.exp (Real.exp (2 * ‖α‖) * Real.pi * r)) (by positivity), FormalMultilinearSeries.ofScalars_norm]
    unfold traceCoeff
    split_ifs with hmod
    · have hn : 2 * (n / 2) = n := by omega
      calc ‖cI α (n / 2) + cI (-α) (n / 2)‖ * r ^ n
          ≤ (‖cI α (n / 2)‖ + ‖cI (-α) (n / 2)‖) * r ^ (2 * (n / 2)) := by
            rw [hn]
            exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg (le_of_lt hr) _)
        _ = ‖cI α (n / 2)‖ * r ^ (2 * (n / 2)) + ‖cI (-α) (n / 2)‖ * r ^ (2 * (n / 2)) := by ring
        _ ≤ Real.exp (Real.exp (2 * ‖α‖) * Real.pi * r) +
              Real.exp (Real.exp (2 * ‖α‖) * Real.pi * r) := by
            gcongr
            · exact norm_cI_mul_pow_le α r (le_of_lt hr) (n / 2)
            · simpa [norm_neg] using norm_cI_mul_pow_le (-α) r (le_of_lt hr) (n / 2)
        _ = 2 * Real.exp (Real.exp (2 * ‖α‖) * Real.pi * r) := by ring
    · rw [norm_zero, zero_mul]
      positivity
  r_pos := ENNReal.ofReal_pos.mpr hr
  hasSum := by
    intro y _
    rw [zero_add]
    refine (hasSum_floquetTrace α y).congr_fun ?_
    intro n
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- **Theorem 4 (Part 2a):** For every `α : ℂ`, `κ₀ ↦ floquetTrace κ₀ α` is entire. -/
theorem theorem4_diff_k0 (α : ℂ) :
    Differentiable ℂ (fun κ₀ : ℂ => floquetTrace κ₀ α) := by
  intro κ₀
  let r : ℝ := ‖κ₀‖ + 1
  have hr : 0 < r := by positivity
  have hps := hasFPowerSeriesOnBall_floquetTrace_of_radius α hr
  have hmem : κ₀ ∈ EMetric.ball (0 : ℂ) (ENNReal.ofReal r) := by
    rw [EMetric.mem_ball, edist_zero_right, ← ofReal_norm_eq_enorm]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith)
  exact hps.differentiableOn.differentiableAt (EMetric.isOpen_ball.mem_nhds hmem)

-- ============================================================================
-- Section 2: Part 2 (`theorem4_diff_alpha`)
-- ============================================================================

private structure HoloParamRegular (g : ℂ → ℝ → ℂ) : Prop where
  contOn : ∀ α : ℂ, ContinuousOn (g α) (Set.Icc 0 (2 * Real.pi))
  diff : ∀ t ∈ Set.Icc 0 (2 * Real.pi), Differentiable ℂ (fun α : ℂ => g α t)
  deriv_contOn : ∀ α : ℂ, ContinuousOn (fun t : ℝ => deriv (fun w : ℂ => g w t) α)
    (Set.Icc 0 (2 * Real.pi))
  bound : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
    ∀ α : ℂ, ‖α‖ ≤ R → ∀ t ∈ Set.Icc 0 (2 * Real.pi), ‖g α t‖ ≤ C
  deriv_bound : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
    ∀ α : ℂ, ‖α‖ ≤ R → ∀ t ∈ Set.Icc 0 (2 * Real.pi),
      ‖deriv (fun w : ℂ => g w t) α‖ ≤ C

private lemma holoParamRegular_twoParam (κ₀ : ℂ) (sign : ℂ) :
    HoloParamRegular (fun α t => κ₀ * Complex.exp (sign * 2 * Complex.I * α * (Real.sin t : ℂ))) where
  contOn := fun α => by
    have hcont : Continuous (fun t : ℝ =>
        κ₀ * Complex.exp (sign * 2 * Complex.I * α * (Real.sin t : ℂ))) := by fun_prop
    exact hcont.continuousOn
  diff := fun t _ => by
    intro α
    have h : HasDerivAt (fun w : ℂ => κ₀ * Complex.exp (sign * 2 * Complex.I * w * (Real.sin t : ℂ)))
        (κ₀ * (Complex.exp (sign * 2 * Complex.I * α * (Real.sin t : ℂ)) *
          (sign * 2 * Complex.I * (Real.sin t : ℂ)))) α := by
      have hlin : HasDerivAt (fun w : ℂ => sign * 2 * Complex.I * w * (Real.sin t : ℂ))
          (sign * 2 * Complex.I * (Real.sin t : ℂ)) α := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((hasDerivAt_id α).const_mul (sign * 2 * Complex.I * (Real.sin t : ℂ)))
      exact (hlin.cexp).const_mul κ₀
    exact h.differentiableAt
  deriv_contOn := fun α => by
    have hderiv_eq : (fun t : ℝ =>
        deriv (fun w : ℂ => κ₀ * Complex.exp (sign * 2 * Complex.I * w * (Real.sin t : ℂ))) α) =
        fun t : ℝ => κ₀ * (Complex.exp (sign * 2 * Complex.I * α * (Real.sin t : ℂ)) *
          (sign * 2 * Complex.I * (Real.sin t : ℂ))) := by
      ext t
      have hlin : HasDerivAt (fun w : ℂ => sign * 2 * Complex.I * w * (Real.sin t : ℂ))
          (sign * 2 * Complex.I * (Real.sin t : ℂ)) α := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((hasDerivAt_id α).const_mul (sign * 2 * Complex.I * (Real.sin t : ℂ)))
      exact ((hlin.cexp).const_mul κ₀).deriv
    rw [hderiv_eq]
    have hcont : Continuous (fun t : ℝ =>
        κ₀ * (Complex.exp (sign * 2 * Complex.I * α * (Real.sin t : ℂ)) *
          (sign * 2 * Complex.I * (Real.sin t : ℂ)))) := by fun_prop
    exact hcont.continuousOn
  bound := fun R hR => by
    refine ⟨‖κ₀‖ * Real.exp (‖sign‖ * 2 * R), by positivity, fun α hα t _ => ?_⟩
    rw [norm_mul, Complex.norm_exp]
    gcongr
    calc (sign * 2 * Complex.I * α * (Real.sin t : ℂ)).re
        ≤ ‖sign * 2 * Complex.I * α * (Real.sin t : ℂ)‖ := Complex.re_le_norm _
      _ = ‖sign‖ * 2 * ‖α‖ * |Real.sin t| := by
          simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, Complex.norm_real,
            Real.norm_eq_abs, mul_one]
      _ ≤ ‖sign‖ * 2 * R * 1 := by
          gcongr
          exact Real.abs_sin_le_one t
      _ = ‖sign‖ * 2 * R := by ring
  deriv_bound := fun R hR => by
    refine ⟨‖κ₀‖ * (Real.exp (‖sign‖ * 2 * R) * (‖sign‖ * 2)), by positivity, fun α hα t _ => ?_⟩
    have hlin : HasDerivAt (fun w : ℂ => sign * 2 * Complex.I * w * (Real.sin t : ℂ))
        (sign * 2 * Complex.I * (Real.sin t : ℂ)) α := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        ((hasDerivAt_id α).const_mul (sign * 2 * Complex.I * (Real.sin t : ℂ)))
    rw [((hlin.cexp).const_mul κ₀).deriv, norm_mul, norm_mul, Complex.norm_exp]
    have h1 : Real.exp (sign * 2 * Complex.I * α * (Real.sin t : ℂ)).re ≤
        Real.exp (‖sign‖ * 2 * R) := by
      apply Real.exp_le_exp.mpr
      calc (sign * 2 * Complex.I * α * (Real.sin t : ℂ)).re
          ≤ ‖sign * 2 * Complex.I * α * (Real.sin t : ℂ)‖ := Complex.re_le_norm _
        _ = ‖sign‖ * 2 * ‖α‖ * |Real.sin t| := by
            simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, Complex.norm_real,
              Real.norm_eq_abs, mul_one]
        _ ≤ ‖sign‖ * 2 * R * 1 := by
            gcongr
            exact Real.abs_sin_le_one t
        _ = ‖sign‖ * 2 * R := by ring
    have h2 : ‖sign * 2 * Complex.I * (Real.sin t : ℂ)‖ ≤ ‖sign‖ * 2 := by
      calc ‖sign * 2 * Complex.I * (Real.sin t : ℂ)‖
          = ‖sign‖ * 2 * |Real.sin t| := by
            simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, Complex.norm_real,
              Real.norm_eq_abs, mul_one]
        _ ≤ ‖sign‖ * 2 * 1 := by
            gcongr
            exact Real.abs_sin_le_one t
        _ = ‖sign‖ * 2 := by ring
    gcongr

private lemma holoParamRegular_step {ψ g : ℂ → ℝ → ℂ} (c : ℂ)
    (hψ : HoloParamRegular ψ) (hg : HoloParamRegular g) :
    HoloParamRegular (fun α s => c * ∫ t in (0 : ℝ)..s, ψ α t * g α t) := by
  have hprod_cont : ∀ α : ℂ, ContinuousOn (fun t : ℝ => ψ α t * g α t) (Set.Icc 0 (2 * Real.pi)) :=
    fun α => (hψ.contOn α).mul (hg.contOn α)
  let F' : ℂ → ℝ → ℂ := fun α t =>
    deriv (fun w => ψ w t) α * g α t + ψ α t * deriv (fun w => g w t) α
  have hF'_cont : ∀ α : ℂ, ContinuousOn (F' α) (Set.Icc 0 (2 * Real.pi)) := fun α =>
    ((hψ.deriv_contOn α).mul (hg.contOn α)).add ((hψ.contOn α).mul (hg.deriv_contOn α))
  have hF'_hasDeriv : ∀ t ∈ Set.Icc 0 (2 * Real.pi), ∀ α : ℂ,
      HasDerivAt (fun w => ψ w t * g w t) (F' α t) α := fun t ht α =>
    ((hψ.diff t ht α).hasDerivAt).mul ((hg.diff t ht α).hasDerivAt)
  have hIcc_sub : ∀ s ∈ Set.Icc 0 (2 * Real.pi), Set.uIcc 0 s ⊆ Set.Icc 0 (2 * Real.pi) := by
    intro s hs t ht
    rw [Set.uIcc_of_le hs.1] at ht
    exact ⟨ht.1, le_trans ht.2 hs.2⟩
  have hIoc_sub : ∀ s ∈ Set.Icc 0 (2 * Real.pi), Set.uIoc 0 s ⊆ Set.Icc 0 (2 * Real.pi) := by
    intro s hs t ht
    rw [Set.uIoc_of_le hs.1] at ht
    exact ⟨le_of_lt ht.1, le_trans ht.2 hs.2⟩
  have hhasDeriv_all : ∀ s ∈ Set.Icc 0 (2 * Real.pi), ∀ α₀ : ℂ,
      HasDerivAt (fun w : ℂ => c * ∫ t in (0 : ℝ)..s, ψ w t * g w t)
        (c * ∫ t in (0 : ℝ)..s, F' α₀ t) α₀ := by
    intro s hs α₀
    let R : ℝ := ‖α₀‖ + 1
    have hR : 0 ≤ R := by positivity
    obtain ⟨Cψ, hCψ, hψb⟩ := hψ.bound R hR
    obtain ⟨Cψ', hCψ', hψ'b⟩ := hψ.deriv_bound R hR
    obtain ⟨Cg, hCg, hgb⟩ := hg.bound R hR
    obtain ⟨Cg', hCg', hg'b⟩ := hg.deriv_bound R hR
    have hF_meas : ∀ᶠ α in nhds α₀,
        AEStronglyMeasurable (fun t => ψ α t * g α t) (volume.restrict (Set.uIoc 0 s)) := by
      refine Filter.Eventually.of_forall fun α => ?_
      exact ((hprod_cont α).mono (hIoc_sub s hs)).aestronglyMeasurable measurableSet_uIoc
    have hF_int : IntervalIntegrable (fun t => ψ α₀ t * g α₀ t) volume 0 s :=
      ((hprod_cont α₀).mono (hIcc_sub s hs)).intervalIntegrable
    have hF'_meas : AEStronglyMeasurable (F' α₀) (volume.restrict (Set.uIoc 0 s)) :=
      ((hF'_cont α₀).mono (hIoc_sub s hs)).aestronglyMeasurable measurableSet_uIoc
    have h_bound : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 s → ∀ α ∈ Metric.ball α₀ 1,
        ‖F' α t‖ ≤ Cψ' * Cg + Cψ * Cg' := by
      refine Filter.Eventually.of_forall fun t ht α hα => ?_
      have htIcc : t ∈ Set.Icc 0 (2 * Real.pi) := hIoc_sub s hs ht
      have hαR : ‖α‖ ≤ R := by
        have hd : ‖α - α₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hα
        calc ‖α‖ = ‖(α - α₀) + α₀‖ := by ring_nf
          _ ≤ ‖α - α₀‖ + ‖α₀‖ := norm_add_le _ _
          _ ≤ 1 + ‖α₀‖ := by linarith
          _ = R := by ring
      calc ‖F' α t‖
          ≤ ‖deriv (fun w => ψ w t) α * g α t‖ + ‖ψ α t * deriv (fun w => g w t) α‖ :=
            norm_add_le _ _
        _ = ‖deriv (fun w => ψ w t) α‖ * ‖g α t‖ + ‖ψ α t‖ * ‖deriv (fun w => g w t) α‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ Cψ' * Cg + Cψ * Cg' := by
            gcongr
            · exact hψ'b α hαR t htIcc
            · exact hgb α hαR t htIcc
            · exact hψb α hαR t htIcc
            · exact hg'b α hαR t htIcc
    have h_diff : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 s → ∀ α ∈ Metric.ball α₀ 1,
        HasDerivAt (fun w => ψ w t * g w t) (F' α t) α := by
      refine Filter.Eventually.of_forall fun t ht α _ => ?_
      exact hF'_hasDeriv t (hIoc_sub s hs ht) α
    have hres := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (ε := (1 : ℝ)) zero_lt_one hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
    exact hres.const_mul c
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α
    have hint : IntegrableOn (fun t => ψ α t * g α t) (Set.uIcc 0 (2 * Real.pi)) volume := by
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
      exact (hprod_cont α).integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval hint
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hprim
    exact continuousOn_const.mul hprim
  · intro s hs α₀
    exact (hhasDeriv_all s hs α₀).differentiableAt
  · intro α₀
    have hint : IntegrableOn (F' α₀) (Set.uIcc 0 (2 * Real.pi)) volume := by
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
      exact (hF'_cont α₀).integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval hint
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hprim
    refine ((continuousOn_const (c := c)).mul hprim).congr ?_
    intro s hs
    exact (hhasDeriv_all s hs α₀).deriv
  · intro R hR
    obtain ⟨Cψ, hCψ, hψb⟩ := hψ.bound R hR
    obtain ⟨Cg, hCg, hgb⟩ := hg.bound R hR
    refine ⟨‖c‖ * ((Cψ * Cg) * (2 * Real.pi)), by positivity, fun α hα s hs => ?_⟩
    rw [norm_mul]
    have hint_le : ‖∫ t in (0 : ℝ)..s, ψ α t * g α t‖ ≤ (Cψ * Cg) * |s - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
      intro t ht
      have htIcc : t ∈ Set.Icc 0 (2 * Real.pi) := hIoc_sub s hs ht
      rw [norm_mul]
      gcongr
      · exact hψb α hα t htIcc
      · exact hgb α hα t htIcc
    have habs : |s - 0| ≤ 2 * Real.pi := by
      rw [sub_zero, abs_of_nonneg hs.1]
      exact hs.2
    calc ‖c‖ * ‖∫ t in (0 : ℝ)..s, ψ α t * g α t‖
        ≤ ‖c‖ * ((Cψ * Cg) * |s - 0|) := by gcongr
      _ ≤ ‖c‖ * ((Cψ * Cg) * (2 * Real.pi)) := by gcongr
  · intro R hR
    obtain ⟨Cψ, hCψ, hψb⟩ := hψ.bound R hR
    obtain ⟨Cψ', hCψ', hψ'b⟩ := hψ.deriv_bound R hR
    obtain ⟨Cg, hCg, hgb⟩ := hg.bound R hR
    obtain ⟨Cg', hCg', hg'b⟩ := hg.deriv_bound R hR
    refine ⟨‖c‖ * ((Cψ' * Cg + Cψ * Cg') * (2 * Real.pi)), by positivity, fun α hα s hs => ?_⟩
    rw [(hhasDeriv_all s hs α).deriv, norm_mul]
    have hint_le : ‖∫ t in (0 : ℝ)..s, F' α t‖ ≤ (Cψ' * Cg + Cψ * Cg') * |s - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
      intro t ht
      have htIcc : t ∈ Set.Icc 0 (2 * Real.pi) := hIoc_sub s hs ht
      calc ‖F' α t‖
          ≤ ‖deriv (fun w => ψ w t) α * g α t‖ + ‖ψ α t * deriv (fun w => g w t) α‖ :=
            norm_add_le _ _
        _ = ‖deriv (fun w => ψ w t) α‖ * ‖g α t‖ + ‖ψ α t‖ * ‖deriv (fun w => g w t) α‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ Cψ' * Cg + Cψ * Cg' := by
            gcongr
            · exact hψ'b α hα t htIcc
            · exact hgb α hα t htIcc
            · exact hψb α hα t htIcc
            · exact hg'b α hα t htIcc
    have habs : |s - 0| ≤ 2 * Real.pi := by
      rw [sub_zero, abs_of_nonneg hs.1]
      exact hs.2
    calc ‖c‖ * ‖∫ t in (0 : ℝ)..s, F' α t‖
        ≤ ‖c‖ * ((Cψ' * Cg + Cψ * Cg') * |s - 0|) := by gcongr
      _ ≤ ‖c‖ * ((Cψ' * Cg + Cψ * Cg') * (2 * Real.pi)) := by gcongr

private lemma holoChen_paramRegular (κ₀ : ℂ) :
    ∀ m : ℕ,
      HoloParamRegular (fun α s =>
        holoChenI (twoParamBishopCurvature κ₀ α) (twoParamBishopCurvature κ₀ (-α)) m s) ∧
      HoloParamRegular (fun α s =>
        holoChenJ (twoParamBishopCurvature κ₀ α) (twoParamBishopCurvature κ₀ (-α)) m s) := by
  have hψP : HoloParamRegular (fun α t => twoParamBishopCurvature κ₀ α t) := by
    have h := holoParamRegular_twoParam κ₀ 1
    simpa [twoParamBishopCurvature] using h
  have hψM : HoloParamRegular (fun α t => twoParamBishopCurvature κ₀ (-α) t) := by
    have h := holoParamRegular_twoParam κ₀ (-1)
    have heq : (fun α t => κ₀ * Complex.exp (-1 * 2 * Complex.I * α * (Real.sin t : ℂ))) =
        fun α t => twoParamBishopCurvature κ₀ (-α) t := by
      ext α t
      simp only [twoParamBishopCurvature]
      congr 2
      ring
    rwa [heq] at h
  intro m
  induction m with
  | zero =>
    have hI0 : HoloParamRegular (fun α s =>
        holoChenI (twoParamBishopCurvature κ₀ α) (twoParamBishopCurvature κ₀ (-α)) 0 s) := by
      have heq : (fun α s =>
          holoChenI (twoParamBishopCurvature κ₀ α) (twoParamBishopCurvature κ₀ (-α)) 0 s) =
          fun _ _ => (1 : ℂ) := by
        ext α s; simp [holoChenI, holoChenPair]
      rw [heq]
      refine ⟨fun _ => continuousOn_const, fun _ _ => differentiable_const _,
        fun _ => by simp [deriv_const]; exact continuousOn_const,
        fun _ _ => ⟨1, zero_le_one, fun _ _ _ _ => by simp⟩,
        fun _ _ => ⟨0, le_rfl, fun _ _ _ _ => by simp⟩⟩
    refine ⟨hI0, ?_⟩
    have hJ0_eq : (fun α s =>
        holoChenJ (twoParamBishopCurvature κ₀ α) (twoParamBishopCurvature κ₀ (-α)) 0 s) =
        fun α s => (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s,
          twoParamBishopCurvature κ₀ (-α) t *
            holoChenI (twoParamBishopCurvature κ₀ α) (twoParamBishopCurvature κ₀ (-α)) 0 t := by
      ext α s
      simp [holoChenJ, holoChenI, holoChenPair]
    rw [hJ0_eq]
    exact holoParamRegular_step (1 / 2 : ℂ) hψM hI0
  | succ m ih =>
    have hI_succ : HoloParamRegular (fun α s =>
        holoChenI (twoParamBishopCurvature κ₀ α) (twoParamBishopCurvature κ₀ (-α)) (m + 1) s) := by
      exact holoParamRegular_step (-(1 / 2 : ℂ)) hψP ih.2
    refine ⟨hI_succ, ?_⟩
    exact holoParamRegular_step (1 / 2 : ℂ) hψM hI_succ

private lemma differentiable_tsum_holoChenI_alpha (κ₀ : ℂ) :
    Differentiable ℂ (fun α : ℂ =>
      ∑' m : ℕ, holoChenI (twoParamBishopCurvature κ₀ α) (twoParamBishopCurvature κ₀ (-α)) m (2 * Real.pi)) := by
  intro α₀
  let U : Set ℂ := Metric.ball α₀ 1
  let R : ℝ := ‖α₀‖ + 1
  let M : ℝ := ‖κ₀‖ * Real.exp (2 * R)
  have hM : 0 ≤ M := by positivity
  have hs : (2 * Real.pi : ℝ) ∈ Set.Icc 0 (2 * Real.pi) := ⟨by linarith [Real.pi_pos], le_rfl⟩
  let u : ℕ → ℝ := fun m => (M * (2 * Real.pi) / 2) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)
  have hu : Summable u := by
    have hexp : Summable (fun n : ℕ => (M * (2 * Real.pi) / 2) ^ n / (Nat.factorial n : ℝ)) :=
      (NormedSpace.expSeries_div_hasSum_exp ℝ (M * (2 * Real.pi) / 2)).summable
    exact hexp.comp_injective (fun a b h => by omega)
  have hdiff : DifferentiableOn ℂ (fun α : ℂ =>
      ∑' m : ℕ, holoChenI (twoParamBishopCurvature κ₀ α) (twoParamBishopCurvature κ₀ (-α)) m (2 * Real.pi)) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu ?_ Metric.isOpen_ball ?_
    · intro m
      exact ((holoChen_paramRegular κ₀ m).1.diff (2 * Real.pi) hs).differentiableOn
    · intro m α hα
      have hαR : ‖α‖ ≤ R := by
        have hd : ‖α - α₀‖ < 1 := by simpa [U, Metric.mem_ball, dist_eq_norm] using hα
        calc ‖α‖ = ‖(α - α₀) + α₀‖ := by ring_nf
          _ ≤ ‖α - α₀‖ + ‖α₀‖ := norm_add_le _ _
          _ ≤ 1 + ‖α₀‖ := by linarith
          _ = R := by ring
      have hPb : ∀ t ∈ Set.Icc 0 (2 * Real.pi), ‖twoParamBishopCurvature κ₀ α t‖ ≤ M := fun t _ =>
        le_trans (norm_twoParam_le κ₀ α t) (by dsimp only [M]; gcongr)
      have hMb : ∀ t ∈ Set.Icc 0 (2 * Real.pi), ‖twoParamBishopCurvature κ₀ (-α) t‖ ≤ M := fun t _ =>
        le_trans (by simpa [norm_neg] using norm_twoParam_le κ₀ (-α) t) (by dsimp only [M]; gcongr)
      exact (holoChen_norm_bound _ _ M hM
        hPb hMb m (2 * Real.pi) hs).1
  exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))

/-- **Theorem 4 (Part 2b):** For every `κ₀ : ℂ`, `α ↦ floquetTrace κ₀ α` is entire. -/
theorem theorem4_diff_alpha (κ₀ : ℂ) :
    Differentiable ℂ (fun α : ℂ => floquetTrace κ₀ α) := by
  have h1 := differentiable_tsum_holoChenI_alpha κ₀
  have h2 : Differentiable ℂ (fun α : ℂ =>
      ∑' m : ℕ, holoChenI (twoParamBishopCurvature κ₀ (-α)) (twoParamBishopCurvature κ₀ α) m (2 * Real.pi)) := by
    have hcomp := h1.comp differentiable_neg
    have heq : ((fun α : ℂ =>
        ∑' m : ℕ, holoChenI (twoParamBishopCurvature κ₀ α) (twoParamBishopCurvature κ₀ (-α)) m (2 * Real.pi)) ∘
        Neg.neg) = fun α : ℂ =>
        ∑' m : ℕ, holoChenI (twoParamBishopCurvature κ₀ (-α)) (twoParamBishopCurvature κ₀ α) m (2 * Real.pi) := by
      ext α
      simp
    rwa [heq] at hcomp
  have hsum := h1.add h2
  have heq : ((fun α : ℂ =>
      ∑' m : ℕ, holoChenI (twoParamBishopCurvature κ₀ α) (twoParamBishopCurvature κ₀ (-α)) m (2 * Real.pi)) +
      fun α : ℂ =>
      ∑' m : ℕ, holoChenI (twoParamBishopCurvature κ₀ (-α)) (twoParamBishopCurvature κ₀ α) m (2 * Real.pi)) =
      fun α : ℂ => floquetTrace κ₀ α := by
    ext α
    simp [floquetTrace, twoParamMonodromy, Matrix.trace]
  rwa [heq] at hsum

-- ============================================================================
-- Section 3: Part 3 (`theorem4_exp_bound`)
-- ============================================================================

private lemma continuous_holoChenPair (ψPlus ψMinus : ℝ → ℂ)
    (hP : Continuous ψPlus) (hM' : Continuous ψMinus) :
    ∀ m : ℕ, Continuous (holoChenI ψPlus ψMinus m) ∧ Continuous (holoChenJ ψPlus ψMinus m) := by
  intro m
  induction m with
  | zero =>
    constructor
    · change Continuous (fun _ : ℝ => (1 : ℂ))
      exact continuous_const
    · change Continuous (fun s : ℝ => (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψMinus t)
      exact continuous_const.mul (intervalIntegral.continuous_primitive (fun a b => hM'.intervalIntegrable a b) 0)
  | succ m ih =>
    have hI : Continuous (holoChenI ψPlus ψMinus (m + 1)) := by
      change Continuous (fun s : ℝ => -(1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψPlus t * holoChenJ ψPlus ψMinus m t)
      exact continuous_const.mul
        (intervalIntegral.continuous_primitive (fun a b => (hP.mul ih.2).intervalIntegrable a b) 0)
    refine ⟨hI, ?_⟩
    change Continuous (fun s : ℝ => (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψMinus t * holoChenI ψPlus ψMinus (m + 1) t)
    exact continuous_const.mul
      (intervalIntegral.continuous_primitive (fun a b => (hM'.mul hI).intervalIntegrable a b) 0)

private lemma holoChen_integral_eqs (ψPlus ψMinus : ℝ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hP : Continuous ψPlus) (hM' : Continuous ψMinus)
    (hPb : ∀ t ∈ Set.Icc 0 (2 * Real.pi), ‖ψPlus t‖ ≤ M)
    (hMb : ∀ t ∈ Set.Icc 0 (2 * Real.pi), ‖ψMinus t‖ ≤ M) :
    let A : ℝ → ℂ := fun s => ∑' m : ℕ, holoChenI ψPlus ψMinus m s
    let B : ℝ → ℂ := fun s => ∑' m : ℕ, holoChenJ ψPlus ψMinus m s
    ContinuousOn A (Set.Icc 0 (2 * Real.pi)) ∧
    ContinuousOn B (Set.Icc 0 (2 * Real.pi)) ∧
    A 0 = 1 ∧ B 0 = 0 ∧
    (∀ s ∈ Set.Icc 0 (2 * Real.pi), A s = 1 - (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψPlus t * B t) ∧
    (∀ s ∈ Set.Icc 0 (2 * Real.pi), B s = (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψMinus t * A t) := by
  intro A B
  have hexp : Summable (fun n : ℕ => (M * Real.pi) ^ n / (Nat.factorial n : ℝ)) :=
    (NormedSpace.expSeries_div_hasSum_exp ℝ (M * Real.pi)).summable
  have heven : Summable (fun m : ℕ => (M * Real.pi) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) :=
    hexp.comp_injective (fun a b h => by omega)
  have hodd : Summable (fun m : ℕ => (M * Real.pi) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) :=
    hexp.comp_injective (fun a b h => by omega)
  have hI_ub : ∀ m : ℕ, ∀ s ∈ Set.Icc 0 (2 * Real.pi),
      ‖holoChenI ψPlus ψMinus m s‖ ≤ (M * Real.pi) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) := by
    intro m s hs
    have hb := (holoChen_norm_bound ψPlus ψMinus M hM hPb hMb m s hs).1
    have hle : M * s / 2 ≤ M * Real.pi := by nlinarith [hs.2]
    have hnn : 0 ≤ M * s / 2 := by have := hs.1; positivity
    exact le_trans hb (by gcongr)
  have hJ_ub : ∀ m : ℕ, ∀ s ∈ Set.Icc 0 (2 * Real.pi),
      ‖holoChenJ ψPlus ψMinus m s‖ ≤ (M * Real.pi) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ) := by
    intro m s hs
    have hb := (holoChen_norm_bound ψPlus ψMinus M hM hPb hMb m s hs).2
    have hle : M * s / 2 ≤ M * Real.pi := by nlinarith [hs.2]
    have hnn : 0 ≤ M * s / 2 := by have := hs.1; positivity
    exact le_trans hb (by gcongr)
  have hA_cont : ContinuousOn A (Set.Icc 0 (2 * Real.pi)) := by
    have hunif := tendstoUniformlyOn_tsum heven hI_ub
    exact hunif.continuousOn (Filter.Eventually.of_forall fun F =>
      continuousOn_finset_sum F fun m _ => (continuous_holoChenPair ψPlus ψMinus hP hM' m).1.continuousOn)
  have hB_cont : ContinuousOn B (Set.Icc 0 (2 * Real.pi)) := by
    have hunif := tendstoUniformlyOn_tsum hodd hJ_ub
    exact hunif.continuousOn (Filter.Eventually.of_forall fun F =>
      continuousOn_finset_sum F fun m _ => (continuous_holoChenPair ψPlus ψMinus hP hM' m).2.continuousOn)
  have hA0 : A 0 = 1 := by
    have hterm : ∀ m : ℕ, holoChenI ψPlus ψMinus m 0 = if m = 0 then 1 else 0 := by
      intro m
      cases m with
      | zero => simp [holoChenI, holoChenPair]
      | succ m => simp [holoChenI, holoChenPair]
    simp [A, hterm]
  have hB0 : B 0 = 0 := by
    have hterm : ∀ m : ℕ, holoChenJ ψPlus ψMinus m 0 = 0 := by
      intro m
      cases m <;> simp [holoChenJ, holoChenPair]
    simp [B, hterm]
  have hA_eq : ∀ s ∈ Set.Icc 0 (2 * Real.pi),
      A s = 1 - (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψPlus t * B t := by
    intro s hs
    have hIoc_sub : Set.uIoc 0 s ⊆ Set.Icc 0 (2 * Real.pi) := by
      intro t ht
      rw [Set.uIoc_of_le hs.1] at ht
      exact ⟨le_of_lt ht.1, le_trans ht.2 hs.2⟩
    have hhasSum_int : HasSum
        (fun m : ℕ => ∫ t in (0 : ℝ)..s, ψPlus t * holoChenJ ψPlus ψMinus m t)
        (∫ t in (0 : ℝ)..s, ψPlus t * B t) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun m _ => M * ((M * Real.pi) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)))
        ?_ ?_ ?_ ?_ ?_
      · intro m
        exact (hP.mul (continuous_holoChenPair ψPlus ψMinus hP hM' m).2).aestronglyMeasurable
      · intro m
        refine Filter.Eventually.of_forall fun t ht => ?_
        have htIcc := hIoc_sub ht
        rw [norm_mul]
        dsimp only
        gcongr
        · exact hPb t htIcc
        · exact hJ_ub m t htIcc
      · exact Filter.Eventually.of_forall fun _ _ => hodd.mul_left M
      · exact intervalIntegrable_const
      · refine Filter.Eventually.of_forall fun t ht => ?_
        have htIcc := hIoc_sub ht
        exact (holoChen_summable ψPlus ψMinus M hM hPb hMb t htIcc).2.hasSum.mul_left (ψPlus t)
    have hsumA : Summable (fun m : ℕ => holoChenI ψPlus ψMinus m s) :=
      (holoChen_summable ψPlus ψMinus M hM hPb hMb s hs).1
    have hshift := hsumA.tsum_eq_zero_add
    have h0 : holoChenI ψPlus ψMinus 0 s = 1 := by simp [holoChenI, holoChenPair]
    have hsucc : (∑' m : ℕ, holoChenI ψPlus ψMinus (m + 1) s) =
        -(1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψPlus t * B t := by
      have hhs := hhasSum_int.mul_left (-(1 / 2 : ℂ))
      exact hhs.tsum_eq
    change ∑' m : ℕ, holoChenI ψPlus ψMinus m s = _
    rw [hshift, h0, hsucc]
    ring
  have hB_eq : ∀ s ∈ Set.Icc 0 (2 * Real.pi),
      B s = (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψMinus t * A t := by
    intro s hs
    have hIoc_sub : Set.uIoc 0 s ⊆ Set.Icc 0 (2 * Real.pi) := by
      intro t ht
      rw [Set.uIoc_of_le hs.1] at ht
      exact ⟨le_of_lt ht.1, le_trans ht.2 hs.2⟩
    have hhasSum_int : HasSum
        (fun m : ℕ => ∫ t in (0 : ℝ)..s, ψMinus t * holoChenI ψPlus ψMinus m t)
        (∫ t in (0 : ℝ)..s, ψMinus t * A t) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun m _ => M * ((M * Real.pi) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)))
        ?_ ?_ ?_ ?_ ?_
      · intro m
        exact (hM'.mul (continuous_holoChenPair ψPlus ψMinus hP hM' m).1).aestronglyMeasurable
      · intro m
        refine Filter.Eventually.of_forall fun t ht => ?_
        have htIcc := hIoc_sub ht
        rw [norm_mul]
        dsimp only
        gcongr
        · exact hMb t htIcc
        · exact hI_ub m t htIcc
      · exact Filter.Eventually.of_forall fun _ _ => heven.mul_left M
      · exact intervalIntegrable_const
      · refine Filter.Eventually.of_forall fun t ht => ?_
        have htIcc := hIoc_sub ht
        exact (holoChen_summable ψPlus ψMinus M hM hPb hMb t htIcc).1.hasSum.mul_left (ψMinus t)
    have hhs := hhasSum_int.mul_left (1 / 2 : ℂ)
    have heq_fun : (fun m : ℕ => (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψMinus t * holoChenI ψPlus ψMinus m t) =
        fun m : ℕ => holoChenJ ψPlus ψMinus m s := by
      ext m
      cases m with
      | zero => simp [holoChenJ, holoChenI, holoChenPair]
      | succ m => rfl
    rw [heq_fun] at hhs
    exact hhs.tsum_eq
  exact ⟨hA_cont, hB_cont, hA0, hB0, hA_eq, hB_eq⟩

private lemma integral_abs_cos_two_pi :
    ∫ t in (0 : ℝ)..(2 * Real.pi), |Real.cos t| = 4 := by
  have hcont : Continuous (fun t : ℝ => |Real.cos t|) := Real.continuous_cos.abs
  have h1 : ∫ t in (0 : ℝ)..(Real.pi / 2), |Real.cos t| = 1 := by
    have hcongr : Set.EqOn (fun t : ℝ => |Real.cos t|) Real.cos (Set.uIcc 0 (Real.pi / 2)) := by
      intro t ht
      rw [Set.uIcc_of_le (by positivity)] at ht
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩)
    rw [intervalIntegral.integral_congr hcongr, integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  have h2 : ∫ t in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos t| = 2 := by
    have hcongr : Set.EqOn (fun t : ℝ => |Real.cos t|) (fun t => -Real.cos t)
        (Set.uIcc (Real.pi / 2) (3 * Real.pi / 2)) := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
      have hcos_le : Real.cos t ≤ 0 := by
        have hshift : Real.cos t = -Real.cos (t - Real.pi) := by
          rw [Real.cos_sub_pi]; ring
        rw [hshift]
        have hnn : 0 ≤ Real.cos (t - Real.pi) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩
        linarith
      exact abs_of_nonpos hcos_le
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg, integral_cos]
    have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      have h : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [h, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hsin3, Real.sin_pi_div_two]
    norm_num
  have h3 : ∫ t in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos t| = 1 := by
    have hcongr : Set.EqOn (fun t : ℝ => |Real.cos t|) Real.cos
        (Set.uIcc (3 * Real.pi / 2) (2 * Real.pi)) := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
      have hcos_nn : 0 ≤ Real.cos t := by
        have hshift : Real.cos t = Real.cos (t - 2 * Real.pi) := by
          rw [Real.cos_sub_two_pi]
        rw [hshift]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2, Real.pi_pos]⟩
      exact abs_of_nonneg hcos_nn
    rw [intervalIntegral.integral_congr hcongr, integral_cos, Real.sin_two_pi]
    have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      have h : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [h, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hsin3]
    norm_num
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
    (hcont.intervalIntegrable (μ := volume) (Real.pi / 2) (3 * Real.pi / 2))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (3 * Real.pi / 2))
    (hcont.intervalIntegrable (μ := volume) (3 * Real.pi / 2) (2 * Real.pi))
  linarith

private lemma hasDerivAt_norm_sq_complex {f : ℝ → ℂ} {f' : ℂ} {s : ℝ}
    (hf : HasDerivAt f f' s) :
    HasDerivAt (fun t : ℝ => ‖f t‖ ^ 2) (2 * (starRingEnd ℂ (f s) * f').re) s := by
  convert hf.norm_sq using 1
  simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma norm_tsum_holoChenI_exp_bound (κ₀ α : ℂ) :
    ‖∑' m : ℕ, holoChenI (twoParamBishopCurvature κ₀ α) (twoParamBishopCurvature κ₀ (-α)) m (2 * Real.pi)‖ ≤
      Real.exp (Real.pi * ‖κ₀‖ + 4 * ‖α‖) := by
  let ψP := twoParamBishopCurvature κ₀ α
  let ψM := twoParamBishopCurvature κ₀ (-α)
  let M : ℝ := ‖κ₀‖ * Real.exp (2 * ‖α‖)
  have hM : 0 ≤ M := by positivity
  have hPb : ∀ t ∈ Set.Icc 0 (2 * Real.pi), ‖ψP t‖ ≤ M := fun t _ => norm_twoParam_le κ₀ α t
  have hMb : ∀ t ∈ Set.Icc 0 (2 * Real.pi), ‖ψM t‖ ≤ M := fun t _ => by
    simpa [norm_neg] using norm_twoParam_le κ₀ (-α) t
  have hPcont : Continuous ψP := continuous_twoParam κ₀ α
  have hMcont : Continuous ψM := continuous_twoParam κ₀ (-α)
  obtain ⟨hA_cont, hB_cont, hA0, hB0, hA_eq, hB_eq⟩ :=
    holoChen_integral_eqs ψP ψM M hM hPcont hMcont hPb hMb
  let A : ℝ → ℂ := fun s => ∑' m : ℕ, holoChenI ψP ψM m s
  let B : ℝ → ℂ := fun s => ∑' m : ℕ, holoChenJ ψP ψM m s
  have hA_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
      HasDerivAt A (-(1 / 2 : ℂ) * ψP s * B s) s := by
    intro s hs
    have hnhds : Set.Icc (0 : ℝ) (2 * Real.pi) ∈ nhds s :=
      Icc_mem_nhds hs.1 hs.2
    have hcont_at : ContinuousAt (fun t => ψP t * B t) s :=
      (hPcont.continuousOn.mul hB_cont).continuousAt hnhds
    have hint : IntervalIntegrable (fun t => ψP t * B t) volume 0 s := by
      have hsub : Set.uIcc 0 s ⊆ Set.Icc 0 (2 * Real.pi) := by
        intro t ht
        rw [Set.uIcc_of_le (le_of_lt hs.1)] at ht
        exact ⟨ht.1, le_trans ht.2 (le_of_lt hs.2)⟩
      exact ((hPcont.continuousOn.mul hB_cont).mono hsub).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter (fun t => ψP t * B t) (nhds s) volume :=
      ((hPcont.continuousOn.mul hB_cont).mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter
        isOpen_Ioo s hs
    have hprim := intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at
    have hftc : HasDerivAt (fun x => 1 - (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..x, ψP t * B t)
        (-(1 / 2 : ℂ) * (ψP s * B s)) s := by
      have h1 := (hasDerivAt_const s (1 : ℂ)).sub (hprim.const_mul (1 / 2 : ℂ))
      simpa [zero_sub, neg_mul] using h1
    have hcongr : (fun x => 1 - (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..x, ψP t * B t) =ᶠ[nhds s] A := by
      filter_upwards [hnhds] with x hx
      exact (hA_eq x hx).symm
    have hfin := hftc.congr_of_eventuallyEq hcongr.symm
    simpa [mul_assoc] using hfin
  have hB_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
      HasDerivAt B ((1 / 2 : ℂ) * ψM s * A s) s := by
    intro s hs
    have hnhds : Set.Icc (0 : ℝ) (2 * Real.pi) ∈ nhds s :=
      Icc_mem_nhds hs.1 hs.2
    have hcont_at : ContinuousAt (fun t => ψM t * A t) s :=
      (hMcont.continuousOn.mul hA_cont).continuousAt hnhds
    have hint : IntervalIntegrable (fun t => ψM t * A t) volume 0 s := by
      have hsub : Set.uIcc 0 s ⊆ Set.Icc 0 (2 * Real.pi) := by
        intro t ht
        rw [Set.uIcc_of_le (le_of_lt hs.1)] at ht
        exact ⟨ht.1, le_trans ht.2 (le_of_lt hs.2)⟩
      exact ((hMcont.continuousOn.mul hA_cont).mono hsub).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter (fun t => ψM t * A t) (nhds s) volume :=
      ((hMcont.continuousOn.mul hA_cont).mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter
        isOpen_Ioo s hs
    have hprim := intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at
    have hftc : HasDerivAt (fun x => (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..x, ψM t * A t)
        ((1 / 2 : ℂ) * (ψM s * A s)) s := hprim.const_mul (1 / 2 : ℂ)
    have hcongr : (fun x => (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..x, ψM t * A t) =ᶠ[nhds s] B := by
      filter_upwards [hnhds] with x hx
      exact (hB_eq x hx).symm
    have hfin := hftc.congr_of_eventuallyEq hcongr.symm
    simpa [mul_assoc] using hfin
  let u : ℝ → ℂ := fun s => Complex.exp (-Complex.I * α * (Real.sin s : ℂ)) * A s
  let v : ℝ → ℂ := fun s => Complex.exp (Complex.I * α * (Real.sin s : ℂ)) * B s
  have hu_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
      HasDerivAt u (-Complex.I * α * (Real.cos s : ℂ) * u s - (κ₀ / 2) * v s) s := by
    intro s hs
    have hsin : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) (Real.cos s : ℂ) s :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (Real.hasDerivAt_sin s)
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * α * (Real.sin t : ℂ)))
        (Complex.exp (-Complex.I * α * (Real.sin s : ℂ)) * (-Complex.I * α * (Real.cos s : ℂ))) s :=
      (hsin.const_mul (-Complex.I * α)).cexp
    have hprod := hexp.mul (hA_deriv s hs)
    convert hprod using 1
    dsimp only [u, v, ψP, twoParamBishopCurvature]
    have hexp_mul : Complex.exp (-Complex.I * α * (Real.sin s : ℂ)) *
        Complex.exp (2 * Complex.I * α * (Real.sin s : ℂ)) =
        Complex.exp (Complex.I * α * (Real.sin s : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc -Complex.I * α * (Real.cos s : ℂ) * (Complex.exp (-Complex.I * α * (Real.sin s : ℂ)) * A s) -
            κ₀ / 2 * (Complex.exp (Complex.I * α * (Real.sin s : ℂ)) * B s)
        = Complex.exp (-Complex.I * α * (Real.sin s : ℂ)) * (-Complex.I * α * (Real.cos s : ℂ)) * A s +
            -(1 / 2 : ℂ) * κ₀ * (Complex.exp (-Complex.I * α * (Real.sin s : ℂ)) *
              Complex.exp (2 * Complex.I * α * (Real.sin s : ℂ))) * B s := by
          rw [hexp_mul]; ring
      _ = Complex.exp (-Complex.I * α * (Real.sin s : ℂ)) * (-Complex.I * α * (Real.cos s : ℂ)) * A s +
            Complex.exp (-Complex.I * α * (Real.sin s : ℂ)) *
              (-(1 / 2 : ℂ) * (κ₀ * Complex.exp (2 * Complex.I * α * (Real.sin s : ℂ))) * B s) := by
          ring
  have hv_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
      HasDerivAt v ((κ₀ / 2) * u s + Complex.I * α * (Real.cos s : ℂ) * v s) s := by
    intro s hs
    have hsin : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) (Real.cos s : ℂ) s :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (Real.hasDerivAt_sin s)
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * α * (Real.sin t : ℂ)))
        (Complex.exp (Complex.I * α * (Real.sin s : ℂ)) * (Complex.I * α * (Real.cos s : ℂ))) s :=
      (hsin.const_mul (Complex.I * α)).cexp
    have hprod := hexp.mul (hB_deriv s hs)
    convert hprod using 1
    dsimp only [u, v, ψM, twoParamBishopCurvature]
    have hexp_mul : Complex.exp (Complex.I * α * (Real.sin s : ℂ)) *
        Complex.exp (2 * Complex.I * -α * (Real.sin s : ℂ)) =
        Complex.exp (-Complex.I * α * (Real.sin s : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc κ₀ / 2 * (Complex.exp (-Complex.I * α * (Real.sin s : ℂ)) * A s) +
            Complex.I * α * (Real.cos s : ℂ) * (Complex.exp (Complex.I * α * (Real.sin s : ℂ)) * B s)
        = Complex.exp (Complex.I * α * (Real.sin s : ℂ)) * (Complex.I * α * (Real.cos s : ℂ)) * B s +
            (1 / 2 : ℂ) * κ₀ * (Complex.exp (Complex.I * α * (Real.sin s : ℂ)) *
              Complex.exp (2 * Complex.I * -α * (Real.sin s : ℂ))) * A s := by
          rw [hexp_mul]; ring
      _ = Complex.exp (Complex.I * α * (Real.sin s : ℂ)) * (Complex.I * α * (Real.cos s : ℂ)) * B s +
            Complex.exp (Complex.I * α * (Real.sin s : ℂ)) *
              ((1 / 2 : ℂ) * (κ₀ * Complex.exp (2 * Complex.I * -α * (Real.sin s : ℂ))) * A s) := by
          ring
  let E : ℝ → ℝ := fun s => ‖u s‖ ^ 2 + ‖v s‖ ^ 2
  let g : ℝ → ℝ := fun t => 2 * ‖α‖ * |Real.cos t| + ‖κ₀‖
  let Φ : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, g t
  let W : ℝ → ℝ := fun s => E s * Real.exp (-Φ s)
  have hg_cont : Continuous g := by
    dsimp only [g]
    fun_prop
  have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ (g s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 s)
      (hg_cont.stronglyMeasurableAtFilter volume (nhds s)) hg_cont.continuousAt
  have hE_cont : ContinuousOn E (Set.Icc 0 (2 * Real.pi)) := by
    have hu_cont : ContinuousOn u (Set.Icc 0 (2 * Real.pi)) :=
      (by fun_prop : Continuous fun s : ℝ => Complex.exp (-Complex.I * α * (Real.sin s : ℂ))).continuousOn.mul hA_cont
    have hv_cont : ContinuousOn v (Set.Icc 0 (2 * Real.pi)) :=
      (by fun_prop : Continuous fun s : ℝ => Complex.exp (Complex.I * α * (Real.sin s : ℂ))).continuousOn.mul hB_cont
    exact ((hu_cont.norm.pow 2).add (hv_cont.norm.pow 2))
  have hΦ_cont : Continuous Φ :=
    intervalIntegral.continuous_primitive (fun a b => hg_cont.intervalIntegrable a b) 0
  have hW_cont : ContinuousOn W (Set.Icc 0 (2 * Real.pi)) := by
    dsimp only [W]; fun_prop
  have hW_deriv_nonpos : ∀ s ∈ interior (Set.Icc (0 : ℝ) (2 * Real.pi)),
      HasDerivAt W ((2 * (starRingEnd ℂ (u s) * (-Complex.I * α * (Real.cos s : ℂ) * u s - (κ₀ / 2) * v s)).re +
        2 * (starRingEnd ℂ (v s) * ((κ₀ / 2) * u s + Complex.I * α * (Real.cos s : ℂ) * v s)).re -
        g s * E s) * Real.exp (-Φ s)) s ∧
      (2 * (starRingEnd ℂ (u s) * (-Complex.I * α * (Real.cos s : ℂ) * u s - (κ₀ / 2) * v s)).re +
        2 * (starRingEnd ℂ (v s) * ((κ₀ / 2) * u s + Complex.I * α * (Real.cos s : ℂ) * v s)).re -
        g s * E s) * Real.exp (-Φ s) ≤ 0 := by
    intro s hs
    rw [interior_Icc] at hs
    have hE_d := (hasDerivAt_norm_sq_complex (hu_deriv s hs)).add
      (hasDerivAt_norm_sq_complex (hv_deriv s hs))
    have hexp_d : HasDerivAt (fun t => Real.exp (-Φ t)) (Real.exp (-Φ s) * (-g s)) s :=
      (hΦ_deriv s).neg.exp
    have hW_d : HasDerivAt W
        ((2 * (starRingEnd ℂ (u s) * (-Complex.I * α * (Real.cos s : ℂ) * u s - (κ₀ / 2) * v s)).re +
          2 * (starRingEnd ℂ (v s) * ((κ₀ / 2) * u s + Complex.I * α * (Real.cos s : ℂ) * v s)).re -
          g s * E s) * Real.exp (-Φ s)) s := by
      convert hE_d.mul hexp_d using 1
      dsimp only [E, Pi.add_apply]
      ring
    refine ⟨hW_d, ?_⟩
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_nonneg _)
    have hre1 : (starRingEnd ℂ (u s) * (-Complex.I * α * (Real.cos s : ℂ) * u s - (κ₀ / 2) * v s)).re ≤
        ‖α‖ * |Real.cos s| * ‖u s‖ ^ 2 + (‖κ₀‖ / 2) * ‖u s‖ * ‖v s‖ := by
      have hsplit : starRingEnd ℂ (u s) * (-Complex.I * α * (Real.cos s : ℂ) * u s - (κ₀ / 2) * v s) =
          starRingEnd ℂ (u s) * (-Complex.I * α * (Real.cos s : ℂ) * u s) +
          starRingEnd ℂ (u s) * (-(κ₀ / 2) * v s) := by ring
      rw [hsplit, Complex.add_re]
      have ha : (starRingEnd ℂ (u s) * (-Complex.I * α * (Real.cos s : ℂ) * u s)).re ≤
          ‖α‖ * |Real.cos s| * ‖u s‖ ^ 2 := by
        calc (starRingEnd ℂ (u s) * (-Complex.I * α * (Real.cos s : ℂ) * u s)).re
            ≤ ‖starRingEnd ℂ (u s) * (-Complex.I * α * (Real.cos s : ℂ) * u s)‖ := Complex.re_le_norm _
          _ = ‖α‖ * |Real.cos s| * ‖u s‖ ^ 2 := by
              simp only [norm_mul, Complex.norm_conj, norm_neg, Complex.norm_I, Complex.norm_real,
                Real.norm_eq_abs, one_mul]
              ring
      have hb : (starRingEnd ℂ (u s) * (-(κ₀ / 2) * v s)).re ≤ (‖κ₀‖ / 2) * ‖u s‖ * ‖v s‖ := by
        calc (starRingEnd ℂ (u s) * (-(κ₀ / 2) * v s)).re
            ≤ ‖starRingEnd ℂ (u s) * (-(κ₀ / 2) * v s)‖ := Complex.re_le_norm _
          _ = (‖κ₀‖ / 2) * ‖u s‖ * ‖v s‖ := by
              simp only [norm_mul, Complex.norm_conj, norm_neg, norm_div, Complex.norm_ofNat]
              ring
      linarith
    have hre2 : (starRingEnd ℂ (v s) * ((κ₀ / 2) * u s + Complex.I * α * (Real.cos s : ℂ) * v s)).re ≤
        ‖α‖ * |Real.cos s| * ‖v s‖ ^ 2 + (‖κ₀‖ / 2) * ‖u s‖ * ‖v s‖ := by
      have hsplit : starRingEnd ℂ (v s) * ((κ₀ / 2) * u s + Complex.I * α * (Real.cos s : ℂ) * v s) =
          starRingEnd ℂ (v s) * (Complex.I * α * (Real.cos s : ℂ) * v s) +
          starRingEnd ℂ (v s) * ((κ₀ / 2) * u s) := by ring
      rw [hsplit, Complex.add_re]
      have ha : (starRingEnd ℂ (v s) * (Complex.I * α * (Real.cos s : ℂ) * v s)).re ≤
          ‖α‖ * |Real.cos s| * ‖v s‖ ^ 2 := by
        calc (starRingEnd ℂ (v s) * (Complex.I * α * (Real.cos s : ℂ) * v s)).re
            ≤ ‖starRingEnd ℂ (v s) * (Complex.I * α * (Real.cos s : ℂ) * v s)‖ := Complex.re_le_norm _
          _ = ‖α‖ * |Real.cos s| * ‖v s‖ ^ 2 := by
              simp only [norm_mul, Complex.norm_conj, Complex.norm_I, Complex.norm_real,
                Real.norm_eq_abs, one_mul]
              ring
      have hb : (starRingEnd ℂ (v s) * ((κ₀ / 2) * u s)).re ≤ (‖κ₀‖ / 2) * ‖u s‖ * ‖v s‖ := by
        calc (starRingEnd ℂ (v s) * ((κ₀ / 2) * u s)).re
            ≤ ‖starRingEnd ℂ (v s) * ((κ₀ / 2) * u s)‖ := Complex.re_le_norm _
          _ = (‖κ₀‖ / 2) * ‖u s‖ * ‖v s‖ := by
              simp only [norm_mul, Complex.norm_conj, norm_div, Complex.norm_ofNat]
              ring
      linarith
    have h2uv : 2 * ‖u s‖ * ‖v s‖ ≤ ‖u s‖ ^ 2 + ‖v s‖ ^ 2 := by
      nlinarith [sq_nonneg (‖u s‖ - ‖v s‖)]
    have hk_nn : 0 ≤ ‖κ₀‖ := by positivity
    dsimp only [g, E]
    nlinarith
  have hanti : AntitoneOn W (Set.Icc 0 (2 * Real.pi)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (2 * Real.pi)) hW_cont ?_ ?_
    · intro s hs
      exact (hW_deriv_nonpos s hs).1.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hW_deriv_nonpos s hs).1.deriv]
      exact (hW_deriv_nonpos s hs).2
  have hW_le : W (2 * Real.pi) ≤ W 0 :=
    hanti ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩
      (by linarith [Real.pi_pos])
  have hW0 : W 0 = 1 := by
    have hΦ0 : Φ 0 = 0 := intervalIntegral.integral_same
    have hu0 : u 0 = 1 := by dsimp only [u, A]; simp [hA0]
    have hv0 : v 0 = 0 := by dsimp only [v, B]; simp [hB0]
    simp [W, E, hΦ0, hu0, hv0]
  have hΦ2pi : Φ (2 * Real.pi) = 8 * ‖α‖ + 2 * Real.pi * ‖κ₀‖ := by
    dsimp only [Φ, g]
    have hcont1 : Continuous (fun t : ℝ => 2 * ‖α‖ * |Real.cos t|) := by fun_prop
    rw [intervalIntegral.integral_add (hcont1.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_abs_cos_two_pi, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    ring
  have hE2pi : E (2 * Real.pi) ≤ Real.exp (8 * ‖α‖ + 2 * Real.pi * ‖κ₀‖) := by
    rw [hW0] at hW_le
    dsimp only [W] at hW_le
    rw [hΦ2pi] at hW_le
    have hmul := mul_le_mul_of_nonneg_right hW_le (Real.exp_nonneg (8 * ‖α‖ + 2 * Real.pi * ‖κ₀‖))
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul
    exact hmul
  have hu2pi : u (2 * Real.pi) = A (2 * Real.pi) := by
    simp [u, Real.sin_two_pi]
  have hsq : ‖A (2 * Real.pi)‖ ^ 2 ≤ (Real.exp (Real.pi * ‖κ₀‖ + 4 * ‖α‖)) ^ 2 := by
    calc ‖A (2 * Real.pi)‖ ^ 2
        = ‖u (2 * Real.pi)‖ ^ 2 := by rw [hu2pi]
      _ ≤ ‖u (2 * Real.pi)‖ ^ 2 + ‖v (2 * Real.pi)‖ ^ 2 := le_add_of_nonneg_right (by positivity)
      _ = E (2 * Real.pi) := rfl
      _ ≤ Real.exp (8 * ‖α‖ + 2 * Real.pi * ‖κ₀‖) := hE2pi
      _ = (Real.exp (Real.pi * ‖κ₀‖ + 4 * ‖α‖)) ^ 2 := by
          rw [sq, ← Real.exp_add]
          congr 1
          ring
  exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).mp hsq

/-- **Theorem 4 (Part 2c):** Global exponential-type bound on `ℂ²`:
    `‖floquetTrace κ₀ α‖ ≤ 2 * exp(π ‖κ₀‖ + 4 ‖α‖)`. -/
theorem theorem4_exp_bound (κ₀ α : ℂ) :
    ‖floquetTrace κ₀ α‖ ≤ 2 * Real.exp (Real.pi * ‖κ₀‖ + 4 * ‖α‖) := by
  have htrace : floquetTrace κ₀ α =
      (∑' m : ℕ, holoChenI (twoParamBishopCurvature κ₀ α) (twoParamBishopCurvature κ₀ (-α)) m (2 * Real.pi)) +
      (∑' m : ℕ, holoChenI (twoParamBishopCurvature κ₀ (-α)) (twoParamBishopCurvature κ₀ α) m (2 * Real.pi)) := by
    simp [floquetTrace, twoParamMonodromy, Matrix.trace]
  rw [htrace]
  have h1 := norm_tsum_holoChenI_exp_bound κ₀ α
  have h2 : ‖∑' m : ℕ, holoChenI (twoParamBishopCurvature κ₀ (-α)) (twoParamBishopCurvature κ₀ α) m (2 * Real.pi)‖ ≤
      Real.exp (Real.pi * ‖κ₀‖ + 4 * ‖α‖) := by
    simpa [norm_neg] using norm_tsum_holoChenI_exp_bound κ₀ (-α)
  calc ‖(∑' m : ℕ, holoChenI (twoParamBishopCurvature κ₀ α) (twoParamBishopCurvature κ₀ (-α)) m (2 * Real.pi)) +
        (∑' m : ℕ, holoChenI (twoParamBishopCurvature κ₀ (-α)) (twoParamBishopCurvature κ₀ α) m (2 * Real.pi))‖
      ≤ ‖∑' m : ℕ, holoChenI (twoParamBishopCurvature κ₀ α) (twoParamBishopCurvature κ₀ (-α)) m (2 * Real.pi)‖ +
        ‖∑' m : ℕ, holoChenI (twoParamBishopCurvature κ₀ (-α)) (twoParamBishopCurvature κ₀ α) m (2 * Real.pi)‖ :=
        norm_add_le _ _
    _ ≤ Real.exp (Real.pi * ‖κ₀‖ + 4 * ‖α‖) + Real.exp (Real.pi * ‖κ₀‖ + 4 * ‖α‖) := by gcongr
    _ = 2 * Real.exp (Real.pi * ‖κ₀‖ + 4 * ‖α‖) := by ring


end DG26.ProofT4Analytic
