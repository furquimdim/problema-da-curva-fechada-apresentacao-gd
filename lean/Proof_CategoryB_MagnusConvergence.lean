import Proof_T2_Fenchel
import TheoremStatements
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Magnus Series Convergence and SO(3) Cut-Locus Avoidance (Theorem 2, Category B)

Formalizes in Lean 4 + Mathlib v4.21.0 (zero `sorry`, zero `admit`, zero custom `axiom`,
zero `grind`, zero `native_decide`):

1. **Banach-Algebra Logarithmic Series Convergence**
   (`magnus_log_converges_of_norm_lt_log2`):
   In any real Banach algebra `A`, under the abstract norm bound
   `‖U - 1‖ ≤ Real.exp M - 1` with `M < Real.log 2` (no ODE derivation assumed),
   we have `‖U - 1‖ < 1`, the Mercator series
   `magnusLog U = ∑' m, ((-1)^m / (m + 1)) • (U - 1)^(m + 1)` converges
   absolutely, and `NormedSpace.exp ℝ (magnusLog U) = U`.

2. **SO(3) Cut-Locus Avoidance under `∫₀ᴸ ‖Ω(s)‖₂ ds < π`**
   (`so3_no_neg_one_eigenvalue_of_norm_lt_pi`):
   For any `C¹` frame curve `F : ℝ → SO(3)` solving `F'(s) = F(s) Ω(s)` on `[0, L]` with
   `F(0) = 1` and continuous spectral-norm majorant `κ` satisfying `∫₀ᴸ κ(s) ds < π`,
   `-1` is not an eigenvalue of `F(L)`: for every unit vector `v ∈ S²`, `(F L).mulVec v ≠ -v`.
-/

namespace DG26.ProofCategoryBMagnusConvergence

open DG26.TheoremStatements DG26.ProofT2Fenchel
open Matrix MeasureTheory Filter Topology

-- ============================================================================
-- 1. Absolute Convergence of the Mercator Logarithmic Series
-- ============================================================================

/-- The Mercator logarithmic series `log U = ∑_{m=0}^∞ ((-1)^m / (m + 1)) (U - 1)^{m + 1}`
    in any real normed algebra `A`. -/
noncomputable def magnusLog {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (U : A) : A :=
  ∑' m : ℕ, ((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ)) • (U - 1) ^ (m + 1)

section MagnusLog

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- If `a` commutes with every term `u m` of a summable sequence, then `a` commutes with `∑' m, u m`. -/
private lemma commute_tsum_right {a : A} {u : ℕ → A} (hu : Summable u)
    (hcomm : ∀ m, Commute a (u m)) : Commute a (∑' m, u m) := by
  have hL : HasSum (fun m => a * u m) (a * ∑' m, u m) :=
    (ContinuousLinearMap.mul ℝ A a).hasSum hu.hasSum
  have hR : HasSum (fun m => u m * a) ((∑' m, u m) * a) :=
    ((ContinuousLinearMap.mul ℝ A).flip a).hasSum hu.hasSum
  have hEq : (fun m => a * u m) = (fun m => u m * a) := funext fun m => (hcomm m).eq
  rw [hEq] at hL
  exact hL.unique hR

/-- Norm bound for the `m`-th term of the Mercator logarithmic series. -/
private lemma norm_magnusLog_term_le (X : A) (m : ℕ) :
    ‖((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ)) • X ^ (m + 1)‖ ≤ ‖X‖ ^ (m + 1) := by
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos m))]
  have hdiv : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (Nat.succ_pos m))]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have hpow : ‖X ^ (m + 1)‖ ≤ ‖X‖ ^ (m + 1) := norm_pow_le' X (Nat.succ_pos m)
  calc
    (1 : ℝ) / ((m + 1 : ℕ) : ℝ) * ‖X ^ (m + 1)‖ ≤ 1 * ‖X ^ (m + 1)‖ :=
      mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
    _ = ‖X ^ (m + 1)‖ := one_mul _
    _ ≤ ‖X‖ ^ (m + 1) := hpow

variable [CompleteSpace A]

/-- Derivative of `t ↦ NormedSpace.exp ℝ (φ t)` when the values of `φ` pairwise commute. -/
private lemma hasDerivAt_exp_of_commute {φ : ℝ → A} {φ' : A} {t : ℝ}
    (hφ : HasDerivAt φ φ' t) (hcomm : ∀ s, Commute (φ t) (φ s)) :
    HasDerivAt (fun s => NormedSpace.exp ℝ (φ s)) (NormedSpace.exp ℝ (φ t) * φ') t := by
  have hsub : HasDerivAt (fun s => φ s - φ t) φ' t := by
    simpa using hφ.sub_const (φ t)
  have h0 : φ t - φ t = 0 := sub_self (φ t)
  have hcomp : HasDerivAt (fun s => NormedSpace.exp ℝ (φ s - φ t)) φ' t := by
    have hfd : HasFDerivAt (NormedSpace.exp ℝ : A → A) (ContinuousLinearMap.id ℝ A) (φ t - φ t) := by
      rw [h0]; exact _root_.hasFDerivAt_exp_zero
    simpa using hfd.comp_hasDerivAt t hsub
  have hmul : HasDerivAt (fun s => NormedSpace.exp ℝ (φ t) * NormedSpace.exp ℝ (φ s - φ t))
      (NormedSpace.exp ℝ (φ t) * φ') t := by
    simpa using (ContinuousLinearMap.mul ℝ A (NormedSpace.exp ℝ (φ t))).hasFDerivAt.comp_hasDerivAt t hcomp
  refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  have hc : Commute (φ t) (φ s - φ t) := (hcomm s).sub_right (Commute.refl (φ t))
  rw [← NormedSpace.exp_add_of_commute hc, add_sub_cancel]

omit [CompleteSpace A] in
/-- Absolute summability (in norm) of the Mercator logarithmic series whenever `‖U - 1‖ < 1`. -/
theorem summable_norm_magnusLog_of_norm_sub_one_lt_one {U : A} (hU : ‖U - 1‖ < 1) :
    Summable (fun m : ℕ => ‖((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ)) • (U - 1) ^ (m + 1)‖) := by
  have hgeom : Summable (fun m : ℕ => ‖U - 1‖ * ‖U - 1‖ ^ m) :=
    (summable_geometric_of_lt_one (norm_nonneg _) hU).mul_left ‖U - 1‖
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hgeom
  calc
    ‖((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ)) • (U - 1) ^ (m + 1)‖
        ≤ ‖U - 1‖ ^ (m + 1) := norm_magnusLog_term_le (U - 1) m
    _ = ‖U - 1‖ * ‖U - 1‖ ^ m := by rw [pow_succ']

/-- Summability of the Mercator logarithmic series whenever `‖U - 1‖ < 1`. -/
theorem summable_magnusLog_of_norm_sub_one_lt_one {U : A} (hU : ‖U - 1‖ < 1) :
    Summable (fun m : ℕ => ((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ)) • (U - 1) ^ (m + 1)) :=
  (summable_norm_magnusLog_of_norm_sub_one_lt_one hU).of_norm

/-- `NormedSpace.exp ℝ (magnusLog U) = U` for every `U` in a real Banach algebra with `‖U - 1‖ < 1`. -/
theorem exp_magnusLog_of_norm_sub_one_lt_one {U : A} (hU : ‖U - 1‖ < 1) :
    NormedSpace.exp ℝ (magnusLog U) = U := by
  set X : A := U - 1 with hX_def
  -- Choose R > 1 such that R * ‖X‖ < 1.
  have hR_exists : ∃ R : ℝ, 1 < R ∧ R * ‖X‖ < 1 := by
    by_cases hX0 : ‖X‖ = 0
    · exact ⟨2, by norm_num, by rw [hX0, mul_zero]; norm_num⟩
    · have hXpos : 0 < ‖X‖ := lt_of_le_of_ne (norm_nonneg X) (Ne.symm hX0)
      refine ⟨(1 + ‖X‖⁻¹) / 2, ?_, ?_⟩
      · have hinv : 1 < ‖X‖⁻¹ := (one_lt_inv₀ hXpos).mpr hU
        linarith
      · have hmul : (1 + ‖X‖⁻¹) / 2 * ‖X‖ = (‖X‖ + 1) / 2 := by
          field_simp [hX0]
          ring
        rw [hmul]
        linarith
  rcases hR_exists with ⟨R, hR1, hRX⟩
  have hR0 : 0 < R := by linarith
  let I : Set ℝ := Set.Ioo (-R) R
  have hI_open : IsOpen I := isOpen_Ioo
  have hI_preconn : IsPreconnected I := isPreconnected_Ioo
  have h0I : (0 : ℝ) ∈ I := ⟨by linarith, hR0⟩
  have h1I : (1 : ℝ) ∈ I := ⟨by linarith, hR1⟩
  -- Define the 1-parameter family f(t) = magnusLog (1 + t • X) and its formal derivative S(t).
  let g : ℕ → ℝ → A := fun m t => (((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ)) * t ^ (m + 1)) • X ^ (m + 1)
  let g' : ℕ → ℝ → A := fun m t => ((-t) ^ m) • X ^ (m + 1)
  let f : ℝ → A := fun t => ∑' m : ℕ, g m t
  let S : ℝ → A := fun t => ∑' m : ℕ, g' m t
  let u : ℕ → ℝ := fun m => ‖X‖ * (R * ‖X‖) ^ m
  have hu_summ : Summable u :=
    (summable_geometric_of_lt_one (mul_nonneg hR0.le (norm_nonneg X)) hRX).mul_left ‖X‖
  have hg_deriv : ∀ m t, t ∈ I → HasDerivAt (g m) (g' m t) t := by
    intro m t _
    have hpow : HasDerivAt (fun s : ℝ => s ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * t ^ m) t := by
      simpa using hasDerivAt_pow (m + 1) t
    have hsc : HasDerivAt (fun s : ℝ => ((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ)) * s ^ (m + 1))
        ((-t) ^ m) t := by
      have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have h1 := hpow.const_mul ((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ))
      convert h1 using 1
      rw [neg_eq_neg_one_mul, mul_pow]
      field_simp [hm_ne]
      ring
    simpa [g, g'] using hsc.smul_const (X ^ (m + 1))
  have hg'_bound : ∀ m t, t ∈ I → ‖g' m t‖ ≤ u m := by
    intro m t ht
    have ht_abs : |t| ≤ R := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    dsimp [g', u]
    rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg]
    have hpowX : ‖X ^ (m + 1)‖ ≤ ‖X‖ ^ (m + 1) := norm_pow_le' X (Nat.succ_pos m)
    calc
      |t| ^ m * ‖X ^ (m + 1)‖ ≤ R ^ m * ‖X‖ ^ (m + 1) := by
        gcongr
      _ = ‖X‖ * (R * ‖X‖) ^ m := by
        rw [mul_pow, pow_succ']
        ring
  have hg0_summ : Summable (fun m => g m 0) := by
    have hzero : (fun m => g m 0) = fun _ => (0 : A) := by
      funext m
      simp [g, zero_pow (Nat.succ_ne_zero m)]
    rw [hzero]
    exact summable_zero
  -- Derivative of f on I via termwise differentiation.
  have hf_deriv : ∀ t ∈ I, HasDerivAt f (S t) t := fun t ht =>
    hasDerivAt_tsum_of_isPreconnected hu_summ hI_open hI_preconn hg_deriv hg'_bound h0I hg0_summ ht
  -- Pairwise commutativity of f(t) and f(s) for all t, s ∈ ℝ.
  have hX_comm_f : ∀ s : ℝ, Commute X (f s) := by
    intro s
    by_cases hs : Summable (fun m => g m s)
    · exact commute_tsum_right hs fun m =>
        ((Commute.refl X).pow_right (m + 1)).smul_right _
    · rw [show f s = 0 from tsum_eq_zero_of_not_summable hs]
      exact Commute.zero_right X
  have hf_comm : ∀ t s : ℝ, Commute (f t) (f s) := by
    intro t s
    by_cases ht : Summable (fun m => g m t)
    · exact (commute_tsum_right ht fun m =>
        ((hX_comm_f s).symm.pow_right (m + 1)).smul_right _).symm
    · rw [show f t = 0 from tsum_eq_zero_of_not_summable ht]
      exact Commute.zero_left (f s)
  -- Key telescoping identity: S(t) * (1 + t • X) = X for all t ∈ I.
  have hS_mul : ∀ t ∈ I, S t * (1 + t • X) = X := by
    intro t ht
    have hS_summ : Summable (fun m => g' m t) :=
      Summable.of_norm_bounded hu_summ fun m => hg'_bound m t ht
    have h1 : HasSum (fun m => g' m t) (S t) := hS_summ.hasSum
    have h2 : HasSum (fun m => g' m t * (t • X)) (S t * (t • X)) :=
      ((ContinuousLinearMap.mul ℝ A).flip (t • X)).hasSum h1
    have hshift : HasSum (fun m => g' (m + 1) t) (S t - X) := by
      have h := (hasSum_nat_add_iff' 1).mpr h1
      simpa [g', Finset.sum_range_one] using h
    have hneg : HasSum (fun m => g' m t * (t • X)) (-(S t - X)) := by
      have h := hshift.neg
      refine h.congr_fun fun m => ?_
      dsimp [g']
      rw [mul_smul_comm, smul_mul_assoc, ← pow_succ, smul_smul, ← neg_smul]
      congr 1
      rw [pow_succ]
      ring
    have hEq : S t * (t • X) = -(S t - X) := h2.unique hneg
    calc
      S t * (1 + t • X) = S t + S t * (t • X) := by rw [mul_add, mul_one]
      _ = S t + -(S t - X) := by rw [hEq]
      _ = X := by abel
  -- Differentiate h(t) = exp(-f(t)) * (1 + t • X) on I: its derivative is identically 0.
  let h : ℝ → A := fun t => NormedSpace.exp ℝ (-f t) * (1 + t • X)
  have hh_deriv : ∀ t ∈ I, HasDerivAt h 0 t := by
    intro t ht
    have hnegf : HasDerivAt (fun s => -f s) (-S t) t := (hf_deriv t ht).neg
    have hcomm_neg : ∀ s, Commute (-f t) (-f s) := fun s => (hf_comm t s).neg_left.neg_right
    have hexp : HasDerivAt (fun s => NormedSpace.exp ℝ (-f s))
        (NormedSpace.exp ℝ (-f t) * (-S t)) t :=
      hasDerivAt_exp_of_commute hnegf hcomm_neg
    have hlin : HasDerivAt (fun s : ℝ => (1 : A) + s • X) X t := by
      simpa using (hasDerivAt_id t |>.smul_const X).const_add (1 : A)
    have hprod := hexp.fun_mul hlin
    convert hprod using 1
    rw [mul_assoc, neg_mul, hS_mul t ht, mul_neg, neg_add_cancel]
  -- Since h' = 0 on the open convex interval I containing 0 and 1, h(1) = h(0).
  have hh_const : h 1 = h 0 := by
    have hdiff : DifferentiableOn ℝ h I :=
      fun t ht => (hh_deriv t ht).differentiableAt.differentiableWithinAt
    have hderiv0 : ∀ t ∈ I, deriv h t = 0 := fun t ht => (hh_deriv t ht).deriv
    exact hI_open.is_const_of_deriv_eq_zero hI_preconn hdiff hderiv0 h1I h0I
  -- Evaluate h(0) = 1 and h(1) = exp(-magnusLog U) * U.
  have hf0 : f 0 = 0 := by
    have hzero : (fun m => g m 0) = fun _ => (0 : A) := by
      funext m
      simp [g, zero_pow (Nat.succ_ne_zero m)]
    simp [f, hzero]
  have hf1 : f 1 = magnusLog U := by
    simp [f, g, magnusLog, hX_def]
  have hh0 : h 0 = 1 := by
    simp [h, hf0, NormedSpace.exp_zero]
  have hh1 : h 1 = NormedSpace.exp ℝ (-magnusLog U) * U := by
    simp [h, hf1, hX_def]
  have hinv : NormedSpace.exp ℝ (-magnusLog U) * U = 1 := by
    rw [← hh1, hh_const, hh0]
  -- Multiply on the left by exp(magnusLog U).
  calc
    NormedSpace.exp ℝ (magnusLog U)
        = NormedSpace.exp ℝ (magnusLog U) * 1 := (mul_one _).symm
    _ = NormedSpace.exp ℝ (magnusLog U) * (NormedSpace.exp ℝ (-magnusLog U) * U) := by rw [hinv]
    _ = (NormedSpace.exp ℝ (magnusLog U) * NormedSpace.exp ℝ (-magnusLog U)) * U := (mul_assoc _ _ _).symm
    _ = NormedSpace.exp ℝ (magnusLog U + -magnusLog U) * U := by
        rw [← NormedSpace.exp_add_of_commute (Commute.refl (magnusLog U)).neg_right]
    _ = U := by simp [NormedSpace.exp_zero]

/-- **Block 1 (Banach-Algebra Logarithmic Series Convergence):**
    Under the abstract norm bound `‖U - 1‖ ≤ exp M - 1` with `M < log 2` in any real Banach
    algebra `A` (no ODE derivation assumed), we have `‖U - 1‖ < 1`, absolute convergence of
    the Mercator series `magnusLog U = log(1 + (U - 1))`, and `NormedSpace.exp ℝ (magnusLog U) = U`. -/
theorem magnus_log_converges_of_norm_lt_log2
    {U : A} {M : ℝ} (hM_lt : M < Real.log 2)
    (hU : ‖U - 1‖ ≤ Real.exp M - 1) :
    ‖U - 1‖ < 1 ∧
    Summable (fun m : ℕ => ‖((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ)) • (U - 1) ^ (m + 1)‖) ∧
    Summable (fun m : ℕ => ((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ)) • (U - 1) ^ (m + 1)) ∧
    NormedSpace.exp ℝ (magnusLog U) = U := by
  have hexp_lt : Real.exp M < 2 := by
    calc
      Real.exp M < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hM_lt
      _ = 2 := Real.exp_log (by norm_num)
  have hnorm_lt : ‖U - 1‖ < 1 := by linarith
  exact ⟨hnorm_lt,
    summable_norm_magnusLog_of_norm_sub_one_lt_one hnorm_lt,
    summable_magnusLog_of_norm_sub_one_lt_one hnorm_lt,
    exp_magnusLog_of_norm_sub_one_lt_one hnorm_lt⟩

end MagnusLog

-- ============================================================================
-- 2. SO(3) Cut-Locus Avoidance under ∫₀ᴸ ‖Ω(s)‖₂ ds < π
-- ============================================================================

section SO3CutLocus

private lemma isSO3_dotProduct_mulVec {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsSO3 M)
    (w : Fin 3 → ℝ) :
    dotProduct (M.mulVec w) (M.mulVec w) = dotProduct w w := by
  calc
    dotProduct (M.mulVec w) (M.mulVec w)
        = dotProduct (M.mulVec w ᵥ* M) w := Matrix.dotProduct_mulVec _ _ _
    _ = dotProduct (M.transpose.mulVec (M.mulVec w)) w := by
        rw [← Matrix.mulVec_transpose]
    _ = dotProduct ((M.transpose * M).mulVec w) w := by
        rw [Matrix.mulVec_mulVec]
    _ = dotProduct w w := by
        rw [hM.1, Matrix.one_mulVec]

private lemma hasDerivAt_mulVec_const {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {M : Matrix (Fin 3) (Fin 3) ℝ} {s : ℝ}
    (h : HasDerivAt F M s) (v : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun t => (F t).mulVec v i) (M.mulVec v i) s := by
  simpa [Matrix.mulVec, dotProduct] using
    HasDerivAt.sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) =>
      (hasDerivAt_matrix_entry h i j).mul_const (v j))

/-- **Block 2 (SO(3) Cut-Locus Avoidance under `∫₀ᴸ ‖Ω(s)‖₂ ds < π`):**
    If `F : ℝ → SO(3)` solves `F'(s) = F(s) Ω(s)` on `[0, L]` (`0 < L`) with `F(0) = 1`
    and `κ` is continuous on `[0, L]` bounding the Euclidean operator norm of `Ω(s)` with
    `∫₀ᴸ κ(s) ds < π`, then for every unit vector `v ∈ S²`, `(F L).mulVec v ≠ -v`
    (so `-1` is not an eigenvalue of `F(L)` and `F(L)` stays strictly away from the cut locus). -/
theorem so3_no_neg_one_eigenvalue_of_norm_lt_pi
    {L : ℝ} (hL : 0 < L)
    {F Ω : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {κ : ℝ → ℝ}
    (hF0 : F 0 = 1)
    (hSO3 : ∀ s ∈ Set.Icc 0 L, IsSO3 (F s))
    (hFderiv : ∀ s ∈ Set.Icc 0 L, HasDerivAt F (F s * Ω s) s)
    (hκ_cont : ContinuousOn κ (Set.Icc 0 L))
    (hκ_bound : ∀ s ∈ Set.Icc 0 L, ∀ w : Fin 3 → ℝ,
      Real.sqrt (dotProduct ((Ω s).mulVec w) ((Ω s).mulVec w)) ≤
        κ s * Real.sqrt (dotProduct w w))
    (hInt : (∫ s in (0 : ℝ)..L, κ s) < Real.pi)
    {v : Fin 3 → ℝ} (hv : dotProduct v v = 1) :
    (F L).mulVec v ≠ -v := by
  let u : ℝ → Fin 3 → ℝ := fun s => (F s).mulVec v
  let u' : ℝ → Fin 3 → ℝ := fun s => (F s * Ω s).mulVec v
  have hu_unit : ∀ s ∈ Set.Icc 0 L, dotProduct (u s) (u s) = 1 := by
    intro s hs
    dsimp [u]
    rw [isSO3_dotProduct_mulVec (hSO3 s hs) v, hv]
  have hu_deriv : ∀ s ∈ Set.Icc 0 L, ∀ i : Fin 3, HasDerivAt (fun t => u t i) (u' s i) s :=
    fun s hs i => hasDerivAt_mulVec_const (hFderiv s hs) v i
  -- Orthogonality ⟨u'(s), u(s)⟩ = 0 on the open interval (0, L).
  have hu'_orth : ∀ s ∈ Set.Ioo 0 L, dotProduct (u' s) (u s) = 0 := by
    intro s hs
    have hdot_deriv : HasDerivAt (fun t => dotProduct (u t) (u t))
        (2 * dotProduct (u' s) (u s)) s := by
      have hterm : ∀ i : Fin 3, HasDerivAt (fun t => u t i * u t i) (2 * (u' s i * u s i)) s := by
        intro i
        have hi := hu_deriv s (Set.Ioo_subset_Icc_self hs) i
        convert hi.mul hi using 1
        ring
      have hsum := HasDerivAt.sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => hterm i)
      convert hsum using 1
      simp [dotProduct, Finset.mul_sum]
    have hconst : (fun t => dotProduct (u t) (u t)) =ᶠ[nhds s] fun _ => (1 : ℝ) := by
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
      exact hu_unit t ht
    have hzero : HasDerivAt (fun t => dotProduct (u t) (u t)) 0 s :=
      (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hconst
    have h2 : 2 * dotProduct (u' s) (u s) = 0 := hdot_deriv.unique hzero
    linarith
  -- Speed bound √⟨u'(s), u'(s)⟩ ≤ κ(s) on [0, L].
  have hu'_norm : ∀ s ∈ Set.Icc 0 L, Real.sqrt (dotProduct (u' s) (u' s)) ≤ κ s := by
    intro s hs
    have hmul : u' s = (F s).mulVec ((Ω s).mulVec v) := by
      dsimp [u']
      rw [Matrix.mulVec_mulVec]
    rw [hmul, isSO3_dotProduct_mulVec (hSO3 s hs)]
    have hb := hκ_bound s hs v
    rwa [hv, Real.sqrt_one, mul_one] at hb
  have hκ_nonneg : ∀ s ∈ Set.Icc 0 L, 0 ≤ κ s := fun s hs =>
    le_trans (Real.sqrt_nonneg _) (hu'_norm s hs)
  -- Define K(t) = ∫₀ᵗ κ(s) ds; by FTC Part 1, K is continuous on [0, L] and K'(t) = κ(t) on (0, L).
  let K : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, κ s
  have hK_int : IntervalIntegrable κ volume 0 L :=
    hκ_cont.intervalIntegrable_of_Icc hL.le
  have hK_cont : ContinuousOn K (Set.Icc 0 L) := by
    have hκ_intOn : IntegrableOn κ (Set.uIcc 0 L) volume := by
      rw [Set.uIcc_of_le hL.le]
      exact hκ_cont.integrableOn_Icc
    have h := intervalIntegral.continuousOn_primitive_interval hκ_intOn
    rwa [Set.uIcc_of_le hL.le] at h
  have hK_deriv : ∀ s ∈ Set.Ioo 0 L, HasDerivAt K (κ s) s := by
    intro s hs
    have hmem : Set.Icc 0 L ∈ nhds s := Icc_mem_nhds hs.1 hs.2
    have hmeas : StronglyMeasurableAtFilter κ (nhds s) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hκ_cont.mono Set.Ioo_subset_Icc_self) s hs
    have hint_s : IntervalIntegrable κ volume 0 s :=
      hK_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hs.1.le hs.2.le))
    exact intervalIntegral.integral_hasDerivAt_right hint_s hmeas (hκ_cont.continuousAt hmem)
  -- Regularized arccos bound for every r ∈ (0, 1):
  -- arccos(r ⟨u(L), v⟩) - arccos(r ⟨u(0), v⟩) ≤ ∫₀ᴸ κ(s) ds.
  have hreg : ∀ r : ℝ, 0 < r → r < 1 →
      Real.arccos (r * dotProduct (u L) v) - Real.arccos (r * dotProduct (u 0) v) ≤
        ∫ s in (0 : ℝ)..L, κ s := by
    intro r hr0 hr1
    let φ : ℝ → ℝ := fun t => r * dotProduct (u t) v
    let φ' : ℝ → ℝ := fun t => r * dotProduct (u' t) v
    let g : ℝ → ℝ := fun t => Real.arccos (φ t)
    let g' : ℝ → ℝ := fun t => -(Real.sqrt (1 - (φ t) ^ 2))⁻¹ * φ' t
    have hφ_abs : ∀ s ∈ Set.Icc 0 L, |φ s| ≤ r := by
      intro s hs
      have hdv : |dotProduct (u s) v| ≤ 1 := abs_dotProduct_le_one (hu_unit s hs) hv
      dsimp [φ]
      rw [abs_mul, abs_of_pos hr0]
      nlinarith
    have hrad_pos : ∀ s ∈ Set.Icc 0 L, 0 < 1 - (φ s) ^ 2 := by
      intro s hs
      have hlt : |φ s| < 1 := lt_of_le_of_lt (hφ_abs s hs) hr1
      have hsq : (φ s) ^ 2 < 1 := by
        nlinarith [sq_abs (φ s), abs_nonneg (φ s)]
      linarith
    have hφ_deriv : ∀ s ∈ Set.Icc 0 L, HasDerivAt φ (φ' s) s := by
      intro s hs
      have hsum : HasDerivAt (fun t => dotProduct (u t) v) (dotProduct (u' s) v) s := by
        simpa [dotProduct] using HasDerivAt.sum
          (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => (hu_deriv s hs i).mul_const (v i))
      simpa [φ, φ'] using hsum.const_mul r
    have hg_deriv : ∀ s ∈ Set.Icc 0 L, HasDerivAt g (g' s) s := by
      intro s hs
      have hlt : |φ s| < 1 := lt_of_le_of_lt (hφ_abs s hs) hr1
      have hne1 : φ s ≠ 1 := by
        intro heq; rw [heq, abs_one] at hlt; exact lt_irrefl _ hlt
      have hnem1 : φ s ≠ -1 := by
        intro heq; rw [heq, abs_neg, abs_one] at hlt; exact lt_irrefl _ hlt
      simpa [g, g', one_div] using (Real.hasDerivAt_arccos hnem1 hne1).comp s (hφ_deriv s hs)
    have hg'_le : ∀ s ∈ Set.Ioo 0 L, g' s ≤ κ s := by
      intro s hs
      have hsIcc : s ∈ Set.Icc 0 L := Set.Ioo_subset_Icc_self hs
      have hsq_rad : 0 < Real.sqrt (1 - (φ s) ^ 2) := Real.sqrt_pos.mpr (hrad_pos s hsIcc)
      have hκ_nn : 0 ≤ κ s := hκ_nonneg s hsIcc
      have horth : (dotProduct (u' s) v) ^ 2 ≤
          dotProduct (u' s) (u' s) * (1 - (dotProduct (u s) v) ^ 2) :=
        dotProduct_sq_le_orth (hu_unit s hsIcc) hv (hu'_orth s hs)
      have h1 : (φ' s) ^ 2 ≤ dotProduct (u' s) (u' s) * (1 - (φ s) ^ 2) := by
        have hr_sq : r ^ 2 ≤ 1 := by nlinarith
        have hdot_nn : 0 ≤ dotProduct (u' s) (u' s) :=
          Finset.sum_nonneg (fun i _ => mul_self_nonneg (u' s i))
        have hsub : 1 - (dotProduct (u s) v) ^ 2 ≤ 1 - (φ s) ^ 2 := by
          dsimp [φ]; rw [mul_pow]; grw [hr_sq]; linarith
        have hstep1 : (φ' s) ^ 2 ≤ (dotProduct (u' s) v) ^ 2 := by
          dsimp [φ']; rw [mul_pow]; grw [hr_sq]; linarith
        have hstep2 : dotProduct (u' s) (u' s) * (1 - (dotProduct (u s) v) ^ 2) ≤
            dotProduct (u' s) (u' s) * (1 - (φ s) ^ 2) := by gcongr
        linarith
      have hdot_le : dotProduct (u' s) (u' s) ≤ (κ s) ^ 2 := by
        have hdot_nn : 0 ≤ dotProduct (u' s) (u' s) :=
          Finset.sum_nonneg (fun i _ => mul_self_nonneg (u' s i))
        have hsqrt := hu'_norm s hsIcc
        rw [← Real.sq_sqrt hdot_nn]
        nlinarith [Real.sqrt_nonneg (dotProduct (u' s) (u' s))]
      have hsq_le : (|φ' s|) ^ 2 ≤ (κ s * Real.sqrt (1 - (φ s) ^ 2)) ^ 2 := by
        rw [sq_abs, mul_pow (κ s), Real.sq_sqrt (le_of_lt (hrad_pos s hsIcc))]
        have hrad_nn : 0 ≤ 1 - (φ s) ^ 2 := (hrad_pos s hsIcc).le
        calc
          (φ' s) ^ 2 ≤ dotProduct (u' s) (u' s) * (1 - (φ s) ^ 2) := h1
          _ ≤ (κ s) ^ 2 * (1 - (φ s) ^ 2) := by gcongr
      have habs_le : |φ' s| ≤ κ s * Real.sqrt (1 - (φ s) ^ 2) := by
        nlinarith [abs_nonneg (φ' s), mul_nonneg hκ_nn hsq_rad.le]
      have hg'_abs : |g' s| ≤ κ s := by
        have hnorm : |g' s| = |φ' s| / Real.sqrt (1 - (φ s) ^ 2) := by
          dsimp [g']
          rw [abs_mul, abs_neg, abs_inv, abs_of_pos hsq_rad, div_eq_inv_mul]
        rw [hnorm, div_le_iff₀ hsq_rad]
        exact habs_le
      exact le_trans (le_abs_self _) hg'_abs
    -- Apply monotonicity to H(t) = g(t) - K(t) on [0, L].
    have hg_cont : ContinuousOn g (Set.Icc 0 L) :=
      fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt
    have hH_cont : ContinuousOn (fun t => g t - K t) (Set.Icc 0 L) := hg_cont.sub hK_cont
    have hH_anti : AntitoneOn (fun t => g t - K t) (Set.Icc 0 L) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 L) hH_cont ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        exact ((hg_deriv s (Set.Ioo_subset_Icc_self hs)).fun_sub
          (hK_deriv s hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hd := (hg_deriv s (Set.Ioo_subset_Icc_self hs)).fun_sub (hK_deriv s hs)
        rw [hd.deriv]
        linarith [hg'_le s hs]
    have hle := hH_anti (Set.left_mem_Icc.mpr hL.le) (Set.right_mem_Icc.mpr hL.le) hL.le
    have hK0 : K 0 = 0 := intervalIntegral.integral_same
    dsimp [K] at hle hK0
    rw [hK0, sub_zero] at hle
    linarith
  -- Take r_n = 1 - 1 / (n + 2) → 1⁻ by continuity of Real.arccos.
  let rn : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hrn_pos : ∀ n : ℕ, 0 < rn n := fun n => by
    have : rn n = ((n : ℝ) + 1) / ((n : ℝ) + 2) := by dsimp [rn]; field_simp; ring
    rw [this]; positivity
  have hrn_lt : ∀ n : ℕ, rn n < 1 := fun n => sub_lt_self 1 (by positivity)
  have hrn_tendsto : Tendsto rn atTop (nhds (1 : ℝ)) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
      have hcomp := tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      refine hcomp.congr fun n => ?_
      simp only [Function.comp, Nat.cast_add, Nat.cast_one]
      ring
    simpa [rn] using tendsto_const_nhds.sub hinv
  have hlim : Tendsto
      (fun n : ℕ => Real.arccos (rn n * dotProduct (u L) v) - Real.arccos (rn n * dotProduct (u 0) v))
      atTop
      (nhds (Real.arccos (dotProduct (u L) v) - Real.arccos (dotProduct (u 0) v))) := by
    have hL_lim : Tendsto (fun n : ℕ => Real.arccos (rn n * dotProduct (u L) v))
        atTop (nhds (Real.arccos (dotProduct (u L) v))) := by
      have hm := hrn_tendsto.mul (tendsto_const_nhds (x := dotProduct (u L) v))
      rw [one_mul] at hm
      exact (Real.continuous_arccos.tendsto _).comp hm
    have h0_lim : Tendsto (fun n : ℕ => Real.arccos (rn n * dotProduct (u 0) v))
        atTop (nhds (Real.arccos (dotProduct (u 0) v))) := by
      have hm := hrn_tendsto.mul (tendsto_const_nhds (x := dotProduct (u 0) v))
      rw [one_mul] at hm
      exact (Real.continuous_arccos.tendsto _).comp hm
    exact hL_lim.sub h0_lim
  have hdist : Real.arccos (dotProduct (u L) v) - Real.arccos (dotProduct (u 0) v) ≤
      ∫ s in (0 : ℝ)..L, κ s :=
    le_of_tendsto hlim (Filter.Eventually.of_forall fun n => hreg (rn n) (hrn_pos n) (hrn_lt n))
  -- Conclude by contradiction: if u(L) = -v, then arccos(-1) - arccos(1) = π ≤ ∫₀ᴸ κ < π.
  intro hneg
  have hu0 : dotProduct (u 0) v = 1 := by
    dsimp [u]
    rw [hF0, Matrix.one_mulVec, hv]
  have huL : dotProduct (u L) v = -1 := by
    dsimp [u]
    rw [hneg, neg_dotProduct, hv]
  rw [huL, hu0, Real.arccos_neg_one, Real.arccos_one, sub_zero] at hdist
  linarith

end SO3CutLocus

end DG26.ProofCategoryBMagnusConvergence
