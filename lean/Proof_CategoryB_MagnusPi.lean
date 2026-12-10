import TheoremStatements
import Proof_CategoryB_MagnusConvergence
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Exact Rodrigues Formula and Optimal Radius `π` for the Matrix Logarithm in `SO(3)` (DG-26)

Formalizes in Lean 4 + Mathlib v4.21.0 (zero `sorry`, zero `admit`, zero custom `axiom`,
zero `grind`, zero `native_decide`):

1. **Block 1 (Exact Rodrigues Formula for `exp : so(3) → SO(3)`):**
   - `skew_cube_eq`: Cayley–Hamilton identity `Ω ^ 3 = -(θ ^ 2) • Ω` for every skew-symmetric
     `Ω ∈ so(3)` with spectral norm `θ = √(Ω₁₀² + Ω₂₀² + Ω₂₁²)`.
   - `rodrigues_exp_eq`: Closed-form Rodrigues formula for `NormedSpace.exp ℝ Ω`:
     - if `θ = 0`, then `Ω = 0` and `NormedSpace.exp ℝ Ω = 1`;
     - if `θ ≠ 0`, then `NormedSpace.exp ℝ Ω = 1 + (sin θ / θ) • Ω + ((1 - cos θ) / θ²) • (Ω * Ω)`.

2. **Block 2 (Exact Rodrigues Inverse on the Open Chart `tr(F) > -1` of `SO(3)`):**
   - `so3_det_add_one`: Algebraic identity `(F + 1).det = 2 * (1 + F.trace)` for `F ∈ SO(3)`.
   - `so3_trace_gt_neg_one_of_no_neg_one_eig`: If `F ∈ SO(3)` has no `-1` eigenvalue on `S²`,
     then `-1 < F.trace`.
   - `so3_rodrigues_log_exists`: For every `F ∈ SO(3)` with `-1 < F.trace`, the explicit
     Rodrigues logarithm `Ω = (θ / (2 sin θ)) • (F - Fᵀ)` (or `0` when `θ = 0`), where
     `θ = arccos ((F.trace - 1) / 2) ∈ [0, π)`, satisfies `Ωᵀ = -Ω`, spectral norm `= θ < π`,
     and `NormedSpace.exp ℝ Ω = F`.

3. **Block 3 (Integrated Optimal Radius `π` Theorem in `SO(3)`):**
   - `so3_magnus_log_exists_of_norm_lt_pi`: Combining cut-locus avoidance
     (`DG26.ProofCategoryBMagnusConvergence.so3_no_neg_one_eigenvalue_of_norm_lt_pi`) with
     `so3_rodrigues_log_exists`, every `C¹` frame curve `F : ℝ → SO(3)` with `F(0) = 1`,
     `F' = F * Ω`, and continuous spectral-norm majorant `κ` satisfying `∫₀ᴸ κ(s) ds < π`
     admits an exact skew-symmetric logarithm `Ω_mag ∈ so(3)` with spectral norm `< π`
     such that `NormedSpace.exp ℝ Ω_mag = F L`.
-/

namespace DG26.ProofCategoryBMagnusPi

open DG26.TheoremStatements
open DG26.ProofCategoryBMagnusConvergence
open Matrix MeasureTheory

-- ============================================================================
-- BLOCK 1: Exact Rodrigues Formula for exp : so(3) → SO(3)
-- ============================================================================

section RodriguesExp

private lemma skew_diag_zero {Ω : Matrix (Fin 3) (Fin 3) ℝ} (hΩ : Ω.transpose = -Ω)
    (i : Fin 3) : Ω i i = 0 := by
  have h : Ω i i = -Ω i i := by
    have := congr_fun (congr_fun hΩ i) i
    simpa [Matrix.transpose_apply] using this
  linarith

private lemma skew_entry_swap {Ω : Matrix (Fin 3) (Fin 3) ℝ} (hΩ : Ω.transpose = -Ω)
    (i j : Fin 3) : Ω i j = -Ω j i := by
  have := congr_fun (congr_fun hΩ j) i
  simpa [Matrix.transpose_apply] using this

/-- Algebraic Cayley–Hamilton identity in `so(3)`: for any skew-symmetric `3 × 3` real matrix
    `Ω` (`Ωᵀ = -Ω`) with `θ = √(Ω 1 0 ^ 2 + Ω 2 0 ^ 2 + Ω 2 1 ^ 2)`, we have
    `Ω ^ 3 = -(θ ^ 2) • Ω`. -/
theorem skew_cube_eq {Ω : Matrix (Fin 3) (Fin 3) ℝ} (hΩ : Ω.transpose = -Ω) :
    Ω ^ 3 = -((Real.sqrt (Ω 1 0 ^ 2 + Ω 2 0 ^ 2 + Ω 2 1 ^ 2)) ^ 2) • Ω := by
  have hsq : (Real.sqrt (Ω 1 0 ^ 2 + Ω 2 0 ^ 2 + Ω 2 1 ^ 2)) ^ 2 =
      Ω 1 0 ^ 2 + Ω 2 0 ^ 2 + Ω 2 1 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have h00 : Ω 0 0 = 0 := skew_diag_zero hΩ 0
  have h11 : Ω 1 1 = 0 := skew_diag_zero hΩ 1
  have h22 : Ω 2 2 = 0 := skew_diag_zero hΩ 2
  have h01 : Ω 0 1 = -Ω 1 0 := skew_entry_swap hΩ 0 1
  have h02 : Ω 0 2 = -Ω 2 0 := skew_entry_swap hΩ 0 2
  have h12 : Ω 1 2 = -Ω 2 1 := skew_entry_swap hΩ 1 2
  rw [hsq, pow_succ, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, h00, h11, h22, h01, h02, h12] <;>
    ring

private lemma skew_eq_zero_of_sqrt_eq_zero {Ω : Matrix (Fin 3) (Fin 3) ℝ}
    (hΩ : Ω.transpose = -Ω)
    (hθ : Real.sqrt (Ω 1 0 ^ 2 + Ω 2 0 ^ 2 + Ω 2 1 ^ 2) = 0) :
    Ω = 0 := by
  have hsum : Ω 1 0 ^ 2 + Ω 2 0 ^ 2 + Ω 2 1 ^ 2 = 0 := by
    have hsq := Real.sq_sqrt (show 0 ≤ Ω 1 0 ^ 2 + Ω 2 0 ^ 2 + Ω 2 1 ^ 2 by positivity)
    rw [hθ] at hsq
    simpa using hsq.symm
  have h10 : Ω 1 0 = 0 := by nlinarith [sq_nonneg (Ω 1 0), sq_nonneg (Ω 2 0), sq_nonneg (Ω 2 1)]
  have h20 : Ω 2 0 = 0 := by nlinarith [sq_nonneg (Ω 1 0), sq_nonneg (Ω 2 0), sq_nonneg (Ω 2 1)]
  have h21 : Ω 2 1 = 0 := by nlinarith [sq_nonneg (Ω 1 0), sq_nonneg (Ω 2 0), sq_nonneg (Ω 2 1)]
  have h00 : Ω 0 0 = 0 := skew_diag_zero hΩ 0
  have h11 : Ω 1 1 = 0 := skew_diag_zero hΩ 1
  have h22 : Ω 2 2 = 0 := skew_diag_zero hΩ 2
  have h01 : Ω 0 1 = -Ω 1 0 := skew_entry_swap hΩ 0 1
  have h02 : Ω 0 2 = -Ω 2 0 := skew_entry_swap hΩ 0 2
  have h12 : Ω 1 2 = -Ω 2 1 := skew_entry_swap hΩ 1 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h11, h22, h01, h02, h12, h10, h20, h21]

/-- **Block 1 (Exact Rodrigues Formula for `exp : so(3) → SO(3)`):**
    For any skew-symmetric `Ω : Matrix (Fin 3) (Fin 3) ℝ` (`Ωᵀ = -Ω`) with spectral norm
    `θ := Real.sqrt (Ω 1 0 ^ 2 + Ω 2 0 ^ 2 + Ω 2 1 ^ 2)`:
    - if `θ = 0`, then `Ω = 0` and `NormedSpace.exp ℝ Ω = 1`;
    - if `θ ≠ 0`, then
      `NormedSpace.exp ℝ Ω = 1 + (Real.sin θ / θ) • Ω + ((1 - Real.cos θ) / θ ^ 2) • (Ω * Ω)`. -/
theorem rodrigues_exp_eq {Ω : Matrix (Fin 3) (Fin 3) ℝ} (hΩ : Ω.transpose = -Ω) :
    let θ := Real.sqrt (Ω 1 0 ^ 2 + Ω 2 0 ^ 2 + Ω 2 1 ^ 2)
    (θ = 0 → Ω = 0 ∧ NormedSpace.exp ℝ Ω = 1) ∧
    (θ ≠ 0 →
      NormedSpace.exp ℝ Ω =
        1 + (Real.sin θ / θ) • Ω + ((1 - Real.cos θ) / θ ^ 2) • (Ω * Ω)) := by
  dsimp only
  set θ := Real.sqrt (Ω 1 0 ^ 2 + Ω 2 0 ^ 2 + Ω 2 1 ^ 2) with hθ_def
  constructor
  · intro hθ0
    have hΩ0 : Ω = 0 := skew_eq_zero_of_sqrt_eq_zero hΩ hθ0
    exact ⟨hΩ0, by rw [hΩ0, NormedSpace.exp_zero]⟩
  · intro hθne
    letI : NormedRing (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.linftyOpNormedRing
    letI : NormedAlgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.linftyOpNormedAlgebra
    let R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t =>
      1 + (Real.sin (t * θ) / θ) • Ω + ((1 - Real.cos (t * θ)) / θ ^ 2) • (Ω * Ω)
    have hcube : Ω * Ω * Ω = -(θ ^ 2) • Ω := by
      have h := skew_cube_eq hΩ
      rw [pow_succ, pow_two] at h
      exact h
    have hR_deriv : ∀ t : ℝ, HasDerivAt R (R t * Ω) t := by
      intro t
      have hlin : HasDerivAt (fun s : ℝ => s * θ) θ t := by
        simpa using (hasDerivAt_id t).mul_const θ
      have hc1 : HasDerivAt (fun s : ℝ => Real.sin (s * θ) / θ) (Real.cos (t * θ)) t := by
        have h1 := ((Real.hasDerivAt_sin (t * θ)).comp t hlin).div_const θ
        convert h1 using 1
        field_simp [hθne]
      have hc2 : HasDerivAt (fun s : ℝ => (1 - Real.cos (s * θ)) / θ ^ 2)
          (Real.sin (t * θ) / θ) t := by
        have hcos := (Real.hasDerivAt_cos (t * θ)).comp t hlin
        have hsub : HasDerivAt (fun s : ℝ => 1 - Real.cos (s * θ))
            (Real.sin (t * θ) * θ) t := by
          convert (hasDerivAt_const t (1 : ℝ)).sub hcos using 1
          ring
        have hdiv := hsub.div_const (θ ^ 2)
        convert hdiv using 1
        field_simp [hθne]
        ring
      have hsum : HasDerivAt R
          (Real.cos (t * θ) • Ω + (Real.sin (t * θ) / θ) • (Ω * Ω)) t := by
        have h0 : HasDerivAt (fun _ : ℝ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 t :=
          hasDerivAt_const t 1
        have hterm1 : HasDerivAt (fun s : ℝ => (Real.sin (s * θ) / θ) • Ω)
            (Real.cos (t * θ) • Ω) t := hc1.smul_const Ω
        have hterm2 : HasDerivAt (fun s : ℝ => ((1 - Real.cos (s * θ)) / θ ^ 2) • (Ω * Ω))
            ((Real.sin (t * θ) / θ) • (Ω * Ω)) t := hc2.smul_const (Ω * Ω)
        simpa [R] using (h0.add hterm1).add hterm2
      convert hsum using 1
      dsimp only [R]
      rw [add_mul, add_mul, one_mul, smul_mul_assoc, smul_mul_assoc, hcube, smul_smul]
      have hcoeff : (1 - Real.cos (t * θ)) / θ ^ 2 * -(θ ^ 2) = Real.cos (t * θ) - 1 := by
        field_simp [hθne]
        ring
      rw [hcoeff]
      ext i j
      simp [Matrix.add_apply, Matrix.smul_apply]
      ring
    -- Differentiate H(s) = R(s) * exp((-s) • Ω) and conclude H is constant.
    let H : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s => R s * NormedSpace.exp ℝ ((-s) • Ω)
    have hH_deriv : ∀ s : ℝ, HasDerivAt H 0 s := by
      intro s
      have hG_base : HasDerivAt (fun u : ℝ => NormedSpace.exp ℝ (u • Ω))
          (NormedSpace.exp ℝ ((-s) • Ω) * Ω) (-s) := by
        simpa [mul_comm] using (hasDerivAt_exp_smul_const (𝕂 := ℝ) Ω (-s))
      have hG : HasDerivAt (fun u : ℝ => NormedSpace.exp ℝ ((-u) • Ω))
          (NormedSpace.exp ℝ ((-s) • Ω) * (-Ω)) s := by
        have hneg : HasDerivAt (fun u : ℝ => -u) (-1 : ℝ) s := (hasDerivAt_id s).neg
        have hcomp := hG_base.scomp s hneg
        convert hcomp using 1
        simp
      have hcomm : Commute Ω (NormedSpace.exp ℝ ((-s) • Ω)) := by
        have h1 : Commute Ω ((-s) • Ω) := (Commute.refl Ω).smul_right (-s)
        exact h1.exp_right ℝ
      have hmul := (hR_deriv s).mul hG
      convert hmul using 1
      calc (0 : Matrix (Fin 3) (Fin 3) ℝ)
          = R s * (Ω * NormedSpace.exp ℝ ((-s) • Ω)) +
              -(R s * (NormedSpace.exp ℝ ((-s) • Ω) * Ω)) := by
            rw [hcomm.eq, add_neg_cancel]
        _ = R s * Ω * NormedSpace.exp ℝ ((-s) • Ω) +
              R s * (NormedSpace.exp ℝ ((-s) • Ω) * -Ω) := by
            simp [Matrix.mul_assoc]
    have hH_const : H 1 = H 0 :=
      is_const_of_deriv_eq_zero (fun s => (hH_deriv s).differentiableAt)
        (fun s => (hH_deriv s).deriv) 1 0
    have hH0 : H 0 = 1 := by
      have hR0 : R 0 = 1 := by
        simp [R, Real.sin_zero, Real.cos_zero]
      simp [H, hR0, NormedSpace.exp_zero]
    have hH1 : R 1 * NormedSpace.exp ℝ ((-1 : ℝ) • Ω) = 1 := hH_const.trans hH0
    have hinv : NormedSpace.exp ℝ ((-1 : ℝ) • Ω) * NormedSpace.exp ℝ ((1 : ℝ) • Ω) = 1 := by
      have hcomm : Commute ((-1 : ℝ) • Ω) ((1 : ℝ) • Ω) :=
        ((Commute.refl Ω).smul_left (-1)).smul_right 1
      rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul, neg_add_cancel, zero_smul,
        NormedSpace.exp_zero]
    have hEq : NormedSpace.exp ℝ Ω = R 1 := by
      calc NormedSpace.exp ℝ Ω
          = 1 * NormedSpace.exp ℝ ((1 : ℝ) • Ω) := by simp
        _ = (R 1 * NormedSpace.exp ℝ ((-1 : ℝ) • Ω)) * NormedSpace.exp ℝ ((1 : ℝ) • Ω) := by
            rw [hH1]
        _ = R 1 * (NormedSpace.exp ℝ ((-1 : ℝ) • Ω) * NormedSpace.exp ℝ ((1 : ℝ) • Ω)) := by
            rw [Matrix.mul_assoc]
        _ = R 1 := by rw [hinv, Matrix.mul_one]
    simpa [R] using hEq

end RodriguesExp

-- ============================================================================
-- BLOCK 2: Exact Rodrigues Inverse on the Open Chart tr(F) > -1 of SO(3)
-- ============================================================================

section RodriguesInverse

/-- Universal degree-2 Cayley–Hamilton / adjugate identity for any `3 × 3` real matrix:
    `F * F - F.trace • F + F.adjugate.trace • 1 = F.adjugate`. -/
private lemma mat3_sq_sub_trace_add_adj_trace (F : Matrix (Fin 3) (Fin 3) ℝ) :
    F * F - F.trace • F + F.adjugate.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ) = F.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.diag, Matrix.adjugate_fin_three,
      Fin.sum_univ_three] <;>
    ring

/-- Universal determinant expansion for `F + 1` on `3 × 3` matrices:
    `(F + 1).det = 1 + F.trace + F.adjugate.trace + F.det`. -/
private lemma mat3_det_add_one (F : Matrix (Fin 3) (Fin 3) ℝ) :
    (F + 1).det = 1 + F.trace + F.adjugate.trace + F.det := by
  simp [Matrix.det_fin_three, Matrix.trace, Matrix.diag, Matrix.adjugate_fin_three,
    Fin.sum_univ_three]
  ring

private lemma isSO3_adjugate_eq_transpose {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : IsSO3 F) :
    F.adjugate = F.transpose := by
  have hmul : F * F.adjugate = 1 := by
    rw [Matrix.mul_adjugate, hF.2, one_smul]
  calc F.adjugate
      = 1 * F.adjugate := (Matrix.one_mul _).symm
    _ = (F.transpose * F) * F.adjugate := by rw [hF.1]
    _ = F.transpose * (F * F.adjugate) := Matrix.mul_assoc _ _ _
    _ = F.transpose := by rw [hmul, Matrix.mul_one]

private lemma isSO3_mul_transpose {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : IsSO3 F) :
    F * F.transpose = 1 :=
  Matrix.mul_eq_one_comm.mp hF.1

/-- For every `F ∈ SO(3)`, `(F + 1).det = 2 * (1 + F.trace)`. -/
theorem so3_det_add_one {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : IsSO3 F) :
    (F + 1).det = 2 * (1 + F.trace) := by
  rw [mat3_det_add_one, isSO3_adjugate_eq_transpose hF, Matrix.trace_transpose, hF.2]
  ring

private lemma isSO3_sq_eq {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : IsSO3 F) :
    F * F = F.trace • F - F.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ) + F.transpose := by
  have h := mat3_sq_sub_trace_add_adj_trace F
  rw [isSO3_adjugate_eq_transpose hF, Matrix.trace_transpose] at h
  ext i j
  have hij := congr_fun (congr_fun h i) j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
  linarith

private lemma isSO3_skew_sq {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : IsSO3 F) :
    (F - F.transpose) * (F - F.transpose) =
      (1 + F.trace) • (F + F.transpose - (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  have hFF : F * F = F.trace • F - F.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ) + F.transpose :=
    isSO3_sq_eq hF
  have hFTFT : F.transpose * F.transpose =
      F.trace • F.transpose - F.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ) + F := by
    have h := congr_arg Matrix.transpose hFF
    simpa [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_transpose] using h
  have hmul : (F - F.transpose) * (F - F.transpose) =
      F * F + F.transpose * F.transpose - (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [sub_mul, mul_sub, mul_sub, isSO3_mul_transpose hF, hF.1]
    ext i j
    simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
    ring
  rw [hmul, hFF, hFTFT]
  ext i j
  simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
  ring

private lemma isSO3_skew_norm_sq {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : IsSO3 F) :
    (F - F.transpose) 1 0 ^ 2 + (F - F.transpose) 2 0 ^ 2 + (F - F.transpose) 2 1 ^ 2 =
      (3 - F.trace) * (1 + F.trace) := by
  have hsq := congr_arg Matrix.trace (isSO3_skew_sq hF)
  have hLHS : ((F - F.transpose) * (F - F.transpose)).trace =
      -2 * ((F - F.transpose) 1 0 ^ 2 + (F - F.transpose) 2 0 ^ 2 + (F - F.transpose) 2 1 ^ 2) := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Fin.sum_univ_three]
    ring
  have hRHS : ((1 + F.trace) • (F + F.transpose - (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))).trace =
      -2 * ((3 - F.trace) * (1 + F.trace)) := by
    simp [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_transpose,
      Matrix.trace_one, Fintype.card_fin]
    ring
  rw [hLHS, hRHS] at hsq
  linarith

private lemma isSO3_trace_le_three {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : IsSO3 F) :
    F.trace ≤ 3 := by
  have hdiag : ∀ i : Fin 3, F i i ≤ 1 := by
    intro i
    have hcol : (F.transpose * F) i i = 1 := by rw [hF.1]; simp
    have hsq : F i i ^ 2 ≤ 1 := by
      have hsum : ∑ k : Fin 3, F k i ^ 2 = 1 := by
        simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using hcol
      have hle : F i i ^ 2 ≤ ∑ k : Fin 3, F k i ^ 2 :=
        Finset.single_le_sum (f := fun k : Fin 3 => F k i ^ 2)
          (fun k _ => sq_nonneg (F k i)) (Finset.mem_univ i)
      linarith
    nlinarith [sq_nonneg (F i i - 1)]
  have htr : F.trace = F 0 0 + F 1 1 + F 2 2 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  linarith [hdiag 0, hdiag 1, hdiag 2]

private lemma isSO3_eq_one_of_trace_eq_three {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : IsSO3 F)
    (htr : F.trace = 3) : F = 1 := by
  have hdiag_le : ∀ i : Fin 3, F i i ≤ 1 := by
    intro i
    have hcol : (F.transpose * F) i i = 1 := by rw [hF.1]; simp
    have hsum : ∑ k : Fin 3, F k i ^ 2 = 1 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using hcol
    have hle : F i i ^ 2 ≤ ∑ k : Fin 3, F k i ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin 3 => F k i ^ 2)
        (fun k _ => sq_nonneg (F k i)) (Finset.mem_univ i)
    nlinarith [sq_nonneg (F i i - 1)]
  have htr_exp : F 0 0 + F 1 1 + F 2 2 = 3 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using htr
  have h00 : F 0 0 = 1 := by linarith [hdiag_le 0, hdiag_le 1, hdiag_le 2]
  have h11 : F 1 1 = 1 := by linarith [hdiag_le 0, hdiag_le 1, hdiag_le 2]
  have h22 : F 2 2 = 1 := by linarith [hdiag_le 0, hdiag_le 1, hdiag_le 2]
  have hc0 : F 0 0 ^ 2 + F 1 0 ^ 2 + F 2 0 ^ 2 = 1 := by
    have h := congr_fun (congr_fun hF.1 0) 0
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, sq] using h
  have hc1 : F 0 1 ^ 2 + F 1 1 ^ 2 + F 2 1 ^ 2 = 1 := by
    have h := congr_fun (congr_fun hF.1 1) 1
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, sq] using h
  have hc2 : F 0 2 ^ 2 + F 1 2 ^ 2 + F 2 2 ^ 2 = 1 := by
    have h := congr_fun (congr_fun hF.1 2) 2
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, sq] using h
  have h10 : F 1 0 = 0 := by nlinarith [sq_nonneg (F 1 0), sq_nonneg (F 2 0)]
  have h20 : F 2 0 = 0 := by nlinarith [sq_nonneg (F 1 0), sq_nonneg (F 2 0)]
  have h01 : F 0 1 = 0 := by nlinarith [sq_nonneg (F 0 1), sq_nonneg (F 2 1)]
  have h21 : F 2 1 = 0 := by nlinarith [sq_nonneg (F 0 1), sq_nonneg (F 2 1)]
  have h02 : F 0 2 = 0 := by nlinarith [sq_nonneg (F 0 2), sq_nonneg (F 1 2)]
  have h12 : F 1 2 = 0 := by nlinarith [sq_nonneg (F 0 2), sq_nonneg (F 1 2)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h00, h11, h22, h10, h20, h01, h21, h02, h12]

private lemma isSO3_neg_one_le_trace {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : IsSO3 F) :
    -1 ≤ F.trace := by
  have hle : F.trace ≤ 3 := isSO3_trace_le_three hF
  have hprod : 0 ≤ (3 - F.trace) * (1 + F.trace) := by
    rw [← isSO3_skew_norm_sq hF]
    positivity
  rcases eq_or_lt_of_le hle with h3 | hlt
  · linarith
  · nlinarith

/-- If `F ∈ SO(3)` has no `-1` eigenvalue on `S²`, then `F.trace > -1`. -/
theorem so3_trace_gt_neg_one_of_no_neg_one_eig
    {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : IsSO3 F)
    (hno : ∀ v : Fin 3 → ℝ, dotProduct v v = 1 → F.mulVec v ≠ -v) :
    -1 < F.trace := by
  have hge : -1 ≤ F.trace := isSO3_neg_one_le_trace hF
  rcases eq_or_lt_of_le hge with hneg | hgt
  · exfalso
    have hdet : (F + 1).det = 0 := by
      rw [so3_det_add_one hF, ← hneg]
      ring
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hdot_pos : 0 < dotProduct v v := by
      have hnn : 0 ≤ dotProduct v v :=
        Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
      rcases eq_or_lt_of_le hnn with hzero | hpos
      · exfalso
        apply hv_ne
        ext i
        have hsum : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0 := by
          simpa [dotProduct, Fin.sum_univ_three, sq] using hzero.symm
        have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
        have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
        have hv2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
        fin_cases i <;> simp [hv0, hv1, hv2]
      · exact hpos
    let r : ℝ := Real.sqrt (dotProduct v v)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hdot_pos
    let u : Fin 3 → ℝ := r⁻¹ • v
    have hu_unit : dotProduct u u = 1 := by
      have hsq : r ^ 2 = dotProduct v v := Real.sq_sqrt hdot_pos.le
      dsimp [u]
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hr_ne : r ≠ 0 := hr_pos.ne'
      rw [← hsq]
      field_simp [hr_ne]
      ring
    have hFv : F.mulVec v = -v := by
      have hadd : F.mulVec v + v = 0 := by
        simpa [Matrix.add_mulVec, Matrix.one_mulVec] using hv_ker
      ext i
      have hi := congr_fun hadd i
      simp only [Pi.add_apply, Pi.zero_apply] at hi
      simp only [Pi.neg_apply]
      linarith
    have hFu : F.mulVec u = -u := by
      dsimp [u]
      rw [Matrix.mulVec_smul, hFv, smul_neg]
    exact hno u hu_unit hFu
  · exact hgt

/-- **Block 2 (Exact Rodrigues Inverse on the Open Chart `tr(F) > -1` of `SO(3)`):**
    For every `F ∈ SO(3)` with `-1 < F.trace`, letting `θ := Real.arccos ((F.trace - 1) / 2)`
    and `Ω := if θ = 0 then 0 else (θ / (2 * Real.sin θ)) • (F - Fᵀ)`, we have:
    - `0 ≤ θ ∧ θ < Real.pi`,
    - `Ωᵀ = -Ω` (`Ω ∈ so(3)`),
    - `Real.sqrt (Ω 1 0 ^ 2 + Ω 2 0 ^ 2 + Ω 2 1 ^ 2) = θ` (and hence `< Real.pi`),
    - `NormedSpace.exp ℝ Ω = F`. -/
theorem so3_rodrigues_log_exists
    {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : IsSO3 F) (htr : -1 < F.trace) :
    let θ := Real.arccos ((F.trace - 1) / 2)
    let Ω := if θ = 0 then (0 : Matrix (Fin 3) (Fin 3) ℝ)
      else (θ / (2 * Real.sin θ)) • (F - F.transpose)
    (0 ≤ θ ∧ θ < Real.pi) ∧
    Ω.transpose = -Ω ∧
    Real.sqrt (Ω 1 0 ^ 2 + Ω 2 0 ^ 2 + Ω 2 1 ^ 2) = θ ∧
    NormedSpace.exp ℝ Ω = F := by
  dsimp only
  set c : ℝ := (F.trace - 1) / 2 with hc_def
  set θ : ℝ := Real.arccos c with hθ_def
  set Ω : Matrix (Fin 3) (Fin 3) ℝ :=
    if θ = 0 then 0 else (θ / (2 * Real.sin θ)) • (F - F.transpose) with hΩ_def
  have htr_le : F.trace ≤ 3 := isSO3_trace_le_three hF
  have hc_gt : -1 < c := by dsimp [c]; linarith
  have hc_le : c ≤ 1 := by dsimp [c]; linarith
  have hθ_nonneg : 0 ≤ θ := Real.arccos_nonneg c
  have hθ_lt_pi : θ < Real.pi := by
    rw [← Real.arccos_neg_one]
    exact Real.arccos_lt_arccos (le_refl (-1)) hc_gt hc_le
  have hcos : Real.cos θ = c := Real.cos_arccos hc_gt.le hc_le
  have htr_cos : F.trace = 1 + 2 * Real.cos θ := by
    rw [hcos]
    dsimp [c]
    ring
  refine ⟨⟨hθ_nonneg, hθ_lt_pi⟩, ?_, ?_, ?_⟩
  · -- Skew-symmetry `Ωᵀ = -Ω`
    by_cases hθ0 : θ = 0
    · simp [Ω, hθ0]
    · simp only [Ω, if_neg hθ0, Matrix.transpose_smul, Matrix.transpose_sub,
        Matrix.transpose_transpose]
      rw [← smul_neg, neg_sub]
  · -- Exact spectral norm `√(Ω₁₀² + Ω₂₀² + Ω₂₁²) = θ`
    by_cases hθ0 : θ = 0
    · simp [Ω, hθ0]
    · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ_nonneg (Ne.symm hθ0)
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
      have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
      have hskew_sq : (F - F.transpose) 1 0 ^ 2 + (F - F.transpose) 2 0 ^ 2 +
          (F - F.transpose) 2 1 ^ 2 = 4 * Real.sin θ ^ 2 := by
        rw [isSO3_skew_norm_sq hF, htr_cos]
        have hpyth := Real.sin_sq_add_cos_sq θ
        nlinarith
      have hΩ_sq : Ω 1 0 ^ 2 + Ω 2 0 ^ 2 + Ω 2 1 ^ 2 = θ ^ 2 := by
        simp only [Ω, if_neg hθ0, Matrix.smul_apply, smul_eq_mul]
        have hfac :
            (θ / (2 * Real.sin θ) * (F - F.transpose) 1 0) ^ 2 +
            (θ / (2 * Real.sin θ) * (F - F.transpose) 2 0) ^ 2 +
            (θ / (2 * Real.sin θ) * (F - F.transpose) 2 1) ^ 2 =
            (θ / (2 * Real.sin θ)) ^ 2 *
              ((F - F.transpose) 1 0 ^ 2 + (F - F.transpose) 2 0 ^ 2 +
                (F - F.transpose) 2 1 ^ 2) := by ring
        rw [hfac, hskew_sq]
        field_simp [hsin_ne]
        ring
      rw [hΩ_sq, Real.sqrt_sq hθ_nonneg]
  · -- Exact exponential `NormedSpace.exp ℝ Ω = F`
    by_cases hθ0 : θ = 0
    · have htr3 : F.trace = 3 := by
        rw [htr_cos, hθ0, Real.cos_zero]
        ring
      have hF1 : F = 1 := isSO3_eq_one_of_trace_eq_three hF htr3
      simp [Ω, hθ0, hF1, NormedSpace.exp_zero]
    · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ_nonneg (Ne.symm hθ0)
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
      have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
      have hΩ_skew : Ω.transpose = -Ω := by
        simp only [Ω, if_neg hθ0, Matrix.transpose_smul, Matrix.transpose_sub,
          Matrix.transpose_transpose]
        rw [← smul_neg, neg_sub]
      have hskew_sq : (F - F.transpose) 1 0 ^ 2 + (F - F.transpose) 2 0 ^ 2 +
          (F - F.transpose) 2 1 ^ 2 = 4 * Real.sin θ ^ 2 := by
        rw [isSO3_skew_norm_sq hF, htr_cos]
        have hpyth := Real.sin_sq_add_cos_sq θ
        nlinarith
      have hnorm : Real.sqrt (Ω 1 0 ^ 2 + Ω 2 0 ^ 2 + Ω 2 1 ^ 2) = θ := by
        have hΩ_sq : Ω 1 0 ^ 2 + Ω 2 0 ^ 2 + Ω 2 1 ^ 2 = θ ^ 2 := by
          simp only [Ω, if_neg hθ0, Matrix.smul_apply, smul_eq_mul]
          have hfac :
              (θ / (2 * Real.sin θ) * (F - F.transpose) 1 0) ^ 2 +
              (θ / (2 * Real.sin θ) * (F - F.transpose) 2 0) ^ 2 +
              (θ / (2 * Real.sin θ) * (F - F.transpose) 2 1) ^ 2 =
              (θ / (2 * Real.sin θ)) ^ 2 *
                ((F - F.transpose) 1 0 ^ 2 + (F - F.transpose) 2 0 ^ 2 +
                  (F - F.transpose) 2 1 ^ 2) := by ring
          rw [hfac, hskew_sq]
          field_simp [hsin_ne]
          ring
        rw [hΩ_sq, Real.sqrt_sq hθ_nonneg]
      have hrod := (rodrigues_exp_eq hΩ_skew).2
      rw [hnorm] at hrod
      rw [hrod hθ0]
      -- Substitute `Ω = (θ / (2 sin θ)) • (F - Fᵀ)` and `(F - Fᵀ)² = (1 + tr F) • (F + Fᵀ - 2 I)`.
      have hΩ_eq : Ω = (θ / (2 * Real.sin θ)) • (F - F.transpose) := by simp [Ω, hθ0]
      have hΩ_mul : Ω * Ω =
          ((θ / (2 * Real.sin θ)) ^ 2 * (1 + F.trace)) •
            (F + F.transpose - (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
        rw [hΩ_eq, smul_mul_assoc, mul_smul_comm, smul_smul, isSO3_skew_sq hF, smul_smul]
        ring_nf
      rw [hΩ_mul, hΩ_eq, smul_smul, smul_smul]
      have hc1 : Real.sin θ / θ * (θ / (2 * Real.sin θ)) = (1 / 2 : ℝ) := by
        field_simp [hθ0, hsin_ne]
        ring
      have hc2 : (1 - Real.cos θ) / θ ^ 2 * ((θ / (2 * Real.sin θ)) ^ 2 * (1 + F.trace)) =
          (1 / 2 : ℝ) := by
        rw [htr_cos]
        have hsin2 : Real.sin θ ^ 2 = (1 - Real.cos θ) * (1 + Real.cos θ) := by
          have hpyth := Real.sin_sq_add_cos_sq θ
          nlinarith
        have hnum : (1 - Real.cos θ) * (1 + (1 + 2 * Real.cos θ)) = 2 * Real.sin θ ^ 2 := by
          rw [hsin2]
          ring
        have hpos_den : (4 : ℝ) * θ ^ 2 * Real.sin θ ^ 2 ≠ 0 := by
          exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hθ0))
            (pow_ne_zero 2 hsin_ne)
        field_simp [hθ0, hsin_ne]
        nlinarith [hsin2]
      rw [hc1, hc2]
      ext i j
      simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
      ring

end RodriguesInverse

-- ============================================================================
-- BLOCK 3: Integrated Optimal Radius π Theorem in SO(3)
-- ============================================================================

section OptimalRadiusPi

/-- **Block 3 (Optimal Radius `π` for the Matrix Logarithm in `SO(3)`):**
    For any `C¹` frame curve `F : ℝ → SO(3)` on `[0, L]` (`0 < L`) with `F(0) = 1`,
    `F'(s) = F(s) Ω(s)`, and continuous spectral-norm majorant `κ` satisfying
    `∫₀ᴸ κ(s) ds < π`, there exists a skew-symmetric matrix `Ω_mag ∈ so(3)` (`Ω_magᵀ = -Ω_mag`)
    with spectral norm `< π` such that `NormedSpace.exp ℝ Ω_mag = F L`. -/
theorem so3_magnus_log_exists_of_norm_lt_pi
    {L : ℝ} (hL : 0 < L)
    {F Ω : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {κ : ℝ → ℝ}
    (hF0 : F 0 = 1)
    (hSO3 : ∀ s ∈ Set.Icc 0 L, IsSO3 (F s))
    (hFderiv : ∀ s ∈ Set.Icc 0 L, HasDerivAt F (F s * Ω s) s)
    (hκ_cont : ContinuousOn κ (Set.Icc 0 L))
    (hκ_bound : ∀ s ∈ Set.Icc 0 L, ∀ w : Fin 3 → ℝ,
      Real.sqrt (dotProduct ((Ω s).mulVec w) ((Ω s).mulVec w)) ≤
        κ s * Real.sqrt (dotProduct w w))
    (hInt : (∫ s in (0 : ℝ)..L, κ s) < Real.pi) :
    ∃ Ω_mag : Matrix (Fin 3) (Fin 3) ℝ,
      Ω_mag.transpose = -Ω_mag ∧
      Real.sqrt (Ω_mag 1 0 ^ 2 + Ω_mag 2 0 ^ 2 + Ω_mag 2 1 ^ 2) < Real.pi ∧
      NormedSpace.exp ℝ Ω_mag = F L := by
  have hFL : IsSO3 (F L) := hSO3 L (Set.right_mem_Icc.mpr hL.le)
  have hno : ∀ v : Fin 3 → ℝ, dotProduct v v = 1 → (F L).mulVec v ≠ -v :=
    fun v hv => so3_no_neg_one_eigenvalue_of_norm_lt_pi hL hF0 hSO3 hFderiv hκ_cont hκ_bound hInt hv
  have htr : -1 < (F L).trace := so3_trace_gt_neg_one_of_no_neg_one_eig hFL hno
  have hrod := so3_rodrigues_log_exists hFL htr
  dsimp only at hrod
  rcases hrod with ⟨⟨_, hθ_lt⟩, hskew, hnorm, hexp⟩
  exact ⟨_, hskew, hnorm.symm ▸ hθ_lt, hexp⟩

end OptimalRadiusPi

end DG26.ProofCategoryBMagnusPi
