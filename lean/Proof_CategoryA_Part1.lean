import TheoremStatements
import Proof_T3_Equiv
import Proof_T3_SpinorODE
import Proof_T4_Locus
import Proof_FormalBridges_SE3
import Proof_Theorem6_Residual
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Category A Formal Bridges & Self-Contained Theorems — Part 1 (DG-26)

This module proves 7 self-contained Category A theorems directly against the sealed
`TheoremStatements.lean` (`Statements/`) and existing proof modules in Lean 4 + Mathlib v4.21.0,
with zero `sorry`, zero `admit`, zero custom `axiom`, zero `grind`, and zero `native_decide`:

1. **GAP-M01 (`besselJNat_superexp_bound`):**
   Super-exponential upper bound `‖J_n(2α)‖ ≤ (|α|^n / n!) * exp(α^2)` for all `n : ℕ`, `α : ℝ`.
2. **GAP-F01 (`bishop_global_periodicity`):**
   Global quasi-periodicity `F(s + L) = F(s) R₁(θ_B)` and `γ(s + L) = γ(s)` for classical Bishop
   solutions satisfying endpoint closure.
3. **GAP-F02 (`frenet_global_uniqueness_SE3`):**
   Global `SE(3)` congruence uniqueness for unnormalized Frenet-Serret solutions.
4. **GAP-F03 (`twoParam_spinor_gauge_bridge`, `twoParam_spinor_gauge_second_order`):**
   Explicit gauge bridge from `IsSpinorSolution (complexBishopCurvature (twoParamFamily κ₀ α hκ))`
   to the exact `HasDerivAt` hypotheses of `twoParam_spinor_elim_second_order`.
5. **GAP-F09 (`spinor_caratheodory_C11_of_bounded`):**
   `C^{1,1}` / Lipschitz regularity (`LipschitzOnWith`) of `a`, `b`, and `spinorTangent (a s) (b s)`
   on `[0, L]` whenever `B.ψ` is bounded on `[0, L]`.
6. **GAP-F12 (`moments_fourier_non_algebraic`):**
   Exact moment/Fourier evaluations `∫₀^{2π} κ = 2π κ₀`, `∫₀^{2π} τ(s) cos s ds = 2π α`,
   polynomial pullback to `MvPolynomial (Fin 2) ℝ`, and non-characterizability of both
   `FrameClosureLocus` and `ClosedCurveLocus` by any finite polynomial system in these functionals.
7. **GAP-F16 (`besselJ0_ofReal_im_zero`, `struveH0_ofReal_im_zero`,
   `struveH0_not_in_homog_bessel_kernel`, `twoParamDisp_eq_frenet_displacement`,
   `theorem6_final_bridges`):**
   Reality of `J₀(2α)` and `H₀(2α)`, non-membership of `H₀` in the homogeneous Bessel kernel,
   and exact identification `twoParamDisp κ₀ α = γ (2π) - γ 0` with the Frenet displacement.
-/

namespace DG26.ProofCategoryAPart1

open DG26.TheoremStatements
open DG26.ProofT3Equiv
open DG26.ProofT3SpinorODE
open DG26.ProofT4Locus
open DG26.ProofFormalBridgesSE3
open DG26.ProofTheorem6Residual
open Matrix MeasureTheory

-- ============================================================================
-- 1. GAP-M01: Super-exponential Bound on J_n(2α)
-- ============================================================================

/-- **GAP-M01 (`besselJNat_superexp_bound`):**
    For all `n : ℕ` and `α : ℝ`,
    `‖J_n(2 α)‖ ≤ (|α| ^ n / n!) * exp(α ^ 2)`. -/
theorem besselJNat_superexp_bound (n : ℕ) (α : ℝ) :
    ‖DG26.TheoremStatements.besselJNat n (2 * α : ℂ)‖ ≤
      (|α| ^ n / (Nat.factorial n : ℝ)) * Real.exp (α ^ 2) := by
  unfold DG26.TheoremStatements.besselJNat
  let f : ℕ → ℂ := fun k =>
    ((-1 : ℂ) ^ k / ((Nat.factorial k : ℂ) * (Nat.factorial (n + k) : ℂ))) *
      ((2 * (α : ℂ)) / 2) ^ (n + 2 * k)
  let c : ℝ := |α| ^ n / (Nat.factorial n : ℝ)
  let g : ℕ → ℝ := fun k => c * ((α ^ 2) ^ k / (Nat.factorial k : ℝ))
  have hexp_sum : HasSum (fun k : ℕ => (α ^ 2) ^ k / (Nat.factorial k : ℝ)) (Real.exp (α ^ 2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ (α ^ 2)
  have hg_sum : HasSum g (c * Real.exp (α ^ 2)) := hexp_sum.mul_left c
  have hle : ∀ k : ℕ, ‖f k‖ ≤ g k := by
    intro k
    have hdiv2 : (2 * (α : ℂ)) / 2 = (α : ℂ) := by ring
    simp only [f, g, c, hdiv2, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
      Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, one_div]
    have hfac_n_pos : (0 : ℝ) < (Nat.factorial n : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hfac_k_pos : (0 : ℝ) < (Nat.factorial k : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hfac_le : (Nat.factorial n : ℝ) ≤ (Nat.factorial (n + k) : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right n k))
    have hpow : |α| ^ (n + 2 * k) = |α| ^ n * (α ^ 2) ^ k := by
      rw [pow_add, pow_mul, sq_abs]
    rw [hpow]
    have hinv_le : ((Nat.factorial k : ℝ) * (Nat.factorial (n + k) : ℝ))⁻¹ ≤
        ((Nat.factorial k : ℝ) * (Nat.factorial n : ℝ))⁻¹ := by
      apply inv_anti₀ (mul_pos hfac_k_pos hfac_n_pos)
      exact mul_le_mul_of_nonneg_left hfac_le (le_of_lt hfac_k_pos)
    have hnn : 0 ≤ |α| ^ n * (α ^ 2) ^ k := by positivity
    calc
      ((Nat.factorial k : ℝ) * (Nat.factorial (n + k) : ℝ))⁻¹ * (|α| ^ n * (α ^ 2) ^ k)
          ≤ ((Nat.factorial k : ℝ) * (Nat.factorial n : ℝ))⁻¹ * (|α| ^ n * (α ^ 2) ^ k) :=
        mul_le_mul_of_nonneg_right hinv_le hnn
      _ = |α| ^ n / (Nat.factorial n : ℝ) * ((α ^ 2) ^ k / (Nat.factorial k : ℝ)) := by
        simp only [div_eq_mul_inv, mul_inv]
        ring
  have hf_norm_summable : Summable (fun k => ‖f k‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg (f k)) hle hg_sum.summable
  have h1 : ‖∑' k, f k‖ ≤ ∑' k, ‖f k‖ := norm_tsum_le_tsum_norm hf_norm_summable
  have h2 : ∑' k, ‖f k‖ ≤ ∑' k, g k :=
    hf_norm_summable.tsum_le_tsum hle hg_sum.summable
  rw [hg_sum.tsum_eq] at h2
  exact h1.trans h2

-- ============================================================================
-- 2. GAP-F01: Global Quasi-Periodicity of Closed Classical Bishop Solutions
-- ============================================================================

private lemma bishopMatrix_transpose (k₁ k₂ : ℝ) :
    (bishopMatrix k₁ k₂).transpose = -bishopMatrix k₁ k₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bishopMatrix]

private lemma bishopHolonomyMatrix_mul_transpose (θ : ℝ) :
    bishopHolonomyMatrix θ * (bishopHolonomyMatrix θ).transpose = 1 := by
  have h := (isSO3_bishopHolonomyMatrix θ).1
  exact Matrix.mul_eq_one_comm.mp h

private lemma bishop_quasiperiodic_components {L : ℝ} (B : BishopCurvatureData L) (s : ℝ) :
    B.k₁ (s + L) = Real.cos B.θ_B * B.k₁ s + Real.sin B.θ_B * B.k₂ s ∧
    B.k₂ (s + L) = -Real.sin B.θ_B * B.k₁ s + Real.cos B.θ_B * B.k₂ s := by
  have hq := B.hψ_quasiperiodic s
  have hexp : Complex.exp (-Complex.I * (B.θ_B : ℂ)) =
      (Real.cos B.θ_B : ℂ) - Complex.I * (Real.sin B.θ_B : ℂ) := by
    have harg : -Complex.I * (B.θ_B : ℂ) = ((-B.θ_B : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hexp] at hq
  have hre := congr_arg Complex.re hq
  have him := congr_arg Complex.im hq
  simp only [complexCurvature, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im] at hre him
  constructor <;> linarith

private lemma bishopMatrix_quasiperiodic_comm {L : ℝ} (B : BishopCurvatureData L) (s : ℝ) :
    bishopMatrix (B.k₁ (s + L)) (B.k₂ (s + L)) * (bishopHolonomyMatrix B.θ_B).transpose =
      (bishopHolonomyMatrix B.θ_B).transpose * bishopMatrix (B.k₁ s) (B.k₂ s) := by
  obtain ⟨hk1, hk2⟩ := bishop_quasiperiodic_components B s
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bishopMatrix, bishopHolonomyMatrix, hk1, hk2,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] <;>
    (first
      | linear_combination -B.k₁ s * Real.cos_sq_add_sin_sq B.θ_B
      | linear_combination -B.k₂ s * Real.cos_sq_add_sin_sq B.θ_B)

/-- **GAP-F01 (`bishop_global_periodicity`):**
    For any `BishopCurvatureData L` and classical solution `(γ, F)` satisfying Bishop frame
    closure `F(L) = F(0) R₁(θ_B)` and position closure `γ(L) = γ(0)`, global quasi-periodicity
    `F(s + L) = F(s) R₁(θ_B)` and global periodicity `γ(s + L) = γ(s)` hold for all `s : ℝ`. -/
theorem bishop_global_periodicity {L : ℝ} (B : BishopCurvatureData L)
    (γ : ℝ → Fin 3 → ℝ) (F : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hsol : IsBishopSolution B γ F)
    (hFclosed : BishopFrameClosed F L B.θ_B)
    (hγclosed : PositionClosed γ L) :
    ∀ s : ℝ, F (s + L) = F s * bishopHolonomyMatrix B.θ_B ∧ γ (s + L) = γ s := by
  rcases hsol with ⟨hF0, hγ0, hSO3, hFderiv, hγderiv⟩
  let R : Matrix (Fin 3) (Fin 3) ℝ := bishopHolonomyMatrix B.θ_B
  have hR_SO3 : IsSO3 R := isSO3_bishopHolonomyMatrix B.θ_B
  -- Step 1: G(s) = F(s + L) * Rᵀ * (F s)ᵀ has derivative 0 everywhere.
  have hGconst : ∀ s i j,
      (F (s + L) * R.transpose * (F s).transpose) i j =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    have hGderiv0 : ∀ i j s,
        HasDerivAt (fun t => (F (t + L) * R.transpose * (F t).transpose) i j) 0 s := by
      intro i j s
      have hshift : HasDerivAt (fun t : ℝ => t + L) 1 s := by
        simpa using (hasDerivAt_id s).add_const L
      have hFshift : HasDerivAt (fun t => F (t + L))
          (F (s + L) * bishopMatrix (B.k₁ (s + L)) (B.k₂ (s + L))) s := by
        apply hasDerivAt_matrix_of_entries
        intro r c
        simpa using (hasDerivAt_matrix_entry (hFderiv (s + L)) r c).comp s hshift
      have hFRT : HasDerivAt (fun t => F (t + L) * R.transpose)
          ((F (s + L) * bishopMatrix (B.k₁ (s + L)) (B.k₂ (s + L))) * R.transpose) s := by
        have hconstR : HasDerivAt (fun _ : ℝ => R.transpose) (0 : Matrix (Fin 3) (Fin 3) ℝ) s :=
          hasDerivAt_matrix_of_entries fun r c => hasDerivAt_const s (R.transpose r c)
        simpa using hasDerivAt_matrix_mul hFshift hconstR
      have hFT : HasDerivAt (fun t => (F t).transpose)
          ((F s * bishopMatrix (B.k₁ s) (B.k₂ s)).transpose) s := by
        apply hasDerivAt_matrix_of_entries
        intro r c
        exact hasDerivAt_matrix_entry (hFderiv s) c r
      have hG : HasDerivAt (fun t => F (t + L) * R.transpose * (F t).transpose)
          ((F (s + L) * bishopMatrix (B.k₁ (s + L)) (B.k₂ (s + L)) * R.transpose) * (F s).transpose +
            (F (s + L) * R.transpose) * (F s * bishopMatrix (B.k₁ s) (B.k₂ s)).transpose) s :=
        hasDerivAt_matrix_mul hFRT hFT
      have hzero :
          (F (s + L) * bishopMatrix (B.k₁ (s + L)) (B.k₂ (s + L)) * R.transpose) * (F s).transpose +
            (F (s + L) * R.transpose) * (F s * bishopMatrix (B.k₁ s) (B.k₂ s)).transpose = 0 := by
        rw [Matrix.transpose_mul, bishopMatrix_transpose]
        have hcomm : bishopMatrix (B.k₁ (s + L)) (B.k₂ (s + L)) * R.transpose =
            R.transpose * bishopMatrix (B.k₁ s) (B.k₂ s) :=
          bishopMatrix_quasiperiodic_comm B s
        calc
          F (s + L) * bishopMatrix (B.k₁ (s + L)) (B.k₂ (s + L)) * R.transpose * (F s).transpose +
              F (s + L) * R.transpose * (-bishopMatrix (B.k₁ s) (B.k₂ s) * (F s).transpose)
              = F (s + L) * (bishopMatrix (B.k₁ (s + L)) (B.k₂ (s + L)) * R.transpose) * (F s).transpose +
                -(F (s + L) * (R.transpose * bishopMatrix (B.k₁ s) (B.k₂ s)) * (F s).transpose) := by
            simp [Matrix.mul_assoc]
          _ = 0 := by rw [hcomm, add_neg_cancel]
      rw [hzero] at hG
      exact hasDerivAt_matrix_entry hG i j
    intro s i j
    have hconst := is_const_of_deriv_eq_zero
      (fun t => (hGderiv0 i j t).differentiableAt)
      (fun t => (hGderiv0 i j t).deriv) s 0
    have h0 : (F (0 + L) * R.transpose * (F 0).transpose) i j =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      have hFL : F L = R := by simpa [BishopFrameClosed, hF0, R] using hFclosed
      have hRRt : R * R.transpose = 1 := bishopHolonomyMatrix_mul_transpose B.θ_B
      simp [hFL, hF0, hRRt]
    exact hconst.trans h0
  -- Step 2: Deduce F(s + L) = F(s) * R for all s.
  have hFper : ∀ s, F (s + L) = F s * R := by
    intro s
    have hGeq : F (s + L) * R.transpose * (F s).transpose = 1 := by
      ext i j; exact hGconst s i j
    have h1 : F (s + L) * R.transpose = F s := by
      calc
        F (s + L) * R.transpose = (F (s + L) * R.transpose) * 1 := (Matrix.mul_one _).symm
        _ = (F (s + L) * R.transpose) * ((F s).transpose * F s) := by rw [(hSO3 s).1]
        _ = (F (s + L) * R.transpose * (F s).transpose) * F s := by simp [Matrix.mul_assoc]
        _ = 1 * F s := by rw [hGeq]
        _ = F s := Matrix.one_mul _
    calc
      F (s + L) = F (s + L) * 1 := (Matrix.mul_one _).symm
      _ = F (s + L) * (R.transpose * R) := by rw [hR_SO3.1]
      _ = (F (s + L) * R.transpose) * R := (Matrix.mul_assoc _ _ _).symm
      _ = F s * R := by rw [h1]
  -- Step 3: Deduce γ(s + L) = γ(s) via d/ds (γ(s + L) - γ(s)) = 0.
  have hγper : ∀ s, γ (s + L) = γ s := by
    intro s
    ext i
    have hd : ∀ t, HasDerivAt (fun u => γ (u + L) i - γ u i) 0 t := by
      intro t
      have hshift : HasDerivAt (fun u : ℝ => u + L) 1 t := by
        simpa using (hasDerivAt_id t).add_const L
      have h1 : HasDerivAt (fun u => γ (u + L) i) (F (t + L) i 0) t := by
        simpa using (hγderiv (t + L) i).comp t hshift
      have hcol : F (t + L) i 0 = F t i 0 := by
        rw [hFper t]
        simp [R, bishopHolonomyMatrix, Matrix.mul_apply, Fin.sum_univ_three]
      simpa [hcol] using h1.sub (hγderiv t i)
    have hconst := is_const_of_deriv_eq_zero
      (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) s 0
    have h0 : γ (0 + L) i - γ 0 i = 0 := by
      have hγL : γ L i = γ 0 i := congrFun hγclosed i
      simp [hγL]
    linarith
  intro s
  exact ⟨hFper s, hγper s⟩

-- ============================================================================
-- 3. GAP-F02: Global SE(3) Congruence Uniqueness for Frenet-Serret Solutions
-- ============================================================================

private lemma frenetMatrix_transpose' (κ τ : ℝ) :
    (frenetMatrix κ τ).transpose = -frenetMatrix κ τ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frenetMatrix]

private lemma isSO3_transpose {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsSO3 A) :
    IsSO3 A.transpose := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_transpose]
    exact Matrix.mul_eq_one_comm.mp hA.1
  · rw [Matrix.det_transpose]
    exact hA.2

/-- **GAP-F02 (`frenet_global_uniqueness_SE3`):**
    Any two (possibly unnormalized) Frenet-Serret solutions `(γ₁, F₁)` and `(γ₂, F₂)` for the
    same `CurvatureTorsionData L` differ by a global rigid motion `(Q, c) ∈ SE(3)`. -/
theorem frenet_global_uniqueness_SE3 {L : ℝ} (D : CurvatureTorsionData L)
    (γ₁ γ₂ : ℝ → Fin 3 → ℝ) (F₁ F₂ : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hSO3₁ : ∀ s, IsSO3 (F₁ s))
    (hF₁ : ∀ s, HasDerivAt F₁ (F₁ s * frenetMatrix (D.κ s) (D.τ s)) s)
    (hγ₁ : ∀ s i, HasDerivAt (fun t => γ₁ t i) (F₁ s i 0) s)
    (hSO3₂ : ∀ s, IsSO3 (F₂ s))
    (hF₂ : ∀ s, HasDerivAt F₂ (F₂ s * frenetMatrix (D.κ s) (D.τ s)) s)
    (hγ₂ : ∀ s i, HasDerivAt (fun t => γ₂ t i) (F₂ s i 0) s) :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ),
      IsSO3 Q ∧ ∀ s, F₂ s = Q * F₁ s ∧ γ₂ s = Q.mulVec (γ₁ s) + c := by
  let Q : Matrix (Fin 3) (Fin 3) ℝ := F₂ 0 * (F₁ 0).transpose
  let c : Fin 3 → ℝ := γ₂ 0 - Q.mulVec (γ₁ 0)
  have hQ_SO3 : IsSO3 Q := isSO3_mul (hSO3₂ 0) (isSO3_transpose (hSO3₁ 0))
  -- Step 1: F₂(s) * F₁(s)ᵀ is constant = Q.
  have hGconst : ∀ s, F₂ s * (F₁ s).transpose = Q := by
    have hGderiv0 : ∀ i j s,
        HasDerivAt (fun t => (F₂ t * (F₁ t).transpose) i j) 0 s := by
      intro i j s
      have hF₁T : HasDerivAt (fun t => (F₁ t).transpose)
          ((F₁ s * frenetMatrix (D.κ s) (D.τ s)).transpose) s := by
        apply hasDerivAt_matrix_of_entries
        intro r col
        exact hasDerivAt_matrix_entry (hF₁ s) col r
      have hG := hasDerivAt_matrix_mul (hF₂ s) hF₁T
      have hzero :
          (F₂ s * frenetMatrix (D.κ s) (D.τ s)) * (F₁ s).transpose +
            F₂ s * (F₁ s * frenetMatrix (D.κ s) (D.τ s)).transpose = 0 := by
        rw [Matrix.transpose_mul, frenetMatrix_transpose']
        simp [Matrix.mul_assoc]
      rw [hzero] at hG
      exact hasDerivAt_matrix_entry hG i j
    intro s
    ext i j
    exact is_const_of_deriv_eq_zero
      (fun t => (hGderiv0 i j t).differentiableAt)
      (fun t => (hGderiv0 i j t).deriv) s 0
  have hF_eq : ∀ s, F₂ s = Q * F₁ s := by
    intro s
    calc
      F₂ s = F₂ s * 1 := (Matrix.mul_one _).symm
      _ = F₂ s * ((F₁ s).transpose * F₁ s) := by rw [(hSO3₁ s).1]
      _ = (F₂ s * (F₁ s).transpose) * F₁ s := (Matrix.mul_assoc _ _ _).symm
      _ = Q * F₁ s := by rw [hGconst s]
  -- Step 2: γ₂(s) - Q.mulVec (γ₁ s) is constant = c.
  have hγ_eq : ∀ s, γ₂ s = Q.mulVec (γ₁ s) + c := by
    intro s
    ext i
    have hd : ∀ t, HasDerivAt (fun u => γ₂ u i - (Q.mulVec (γ₁ u)) i) 0 t := by
      intro t
      have hQγ : HasDerivAt (fun u => (Q.mulVec (γ₁ u)) i) ((Q * F₁ t) i 0) t := by
        have hsum : HasDerivAt (fun u => ∑ j : Fin 3, Q i j * γ₁ u j)
            (∑ j : Fin 3, Q i j * F₁ t j 0) t := by
          simpa using HasDerivAt.sum
            (fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) => (hγ₁ t j).const_mul (Q i j))
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hsum
      have hsub := (hγ₂ t i).sub hQγ
      simpa [hF_eq t] using hsub
    have hconst := is_const_of_deriv_eq_zero
      (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) s 0
    simp only [Pi.add_apply, Pi.sub_apply, c]
    linarith
  exact ⟨Q, c, hQ_SO3, fun s => ⟨hF_eq s, hγ_eq s⟩⟩

-- ============================================================================
-- 4. GAP-F03: Spinor Gauge Bridge for twoParamFamily → twoParam_spinor_elim_second_order
-- ============================================================================

private lemma bishopPhase_twoParamFamily (κ₀ α : ℝ) (hκ : 0 < κ₀) (s : ℝ) :
    bishopPhase (twoParamFamily κ₀ α hκ).τ s = 2 * α * Real.sin s := by
  unfold bishopPhase twoParamFamily
  dsimp only
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt (fun u : ℝ => 2 * α * Real.sin u) (2 * α * Real.cos t) t := by
    intro t _
    exact (Real.hasDerivAt_sin t).const_mul (2 * α)
  have hint : IntervalIntegrable (fun u : ℝ => 2 * α * Real.cos u) volume 0 s :=
    (continuous_const.mul Real.continuous_cos).intervalIntegrable 0 s
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

private lemma complexBishopCurvature_twoParamFamily (κ₀ α : ℝ) (hκ : 0 < κ₀) :
    complexBishopCurvature (twoParamFamily κ₀ α hκ) =
      twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ) := by
  ext s
  unfold complexBishopCurvature twoParamBishopCurvature
  rw [bishopPhase_twoParamFamily κ₀ α hκ s]
  dsimp only [twoParamFamily]
  congr 1
  congr 1
  push_cast
  ring

/-- **GAP-F03 (`twoParam_spinor_gauge_bridge`):**
    Under the gauge transformation
    `φ₁(s) = exp(-i α sin s) a(s)`, `φ₂(s) = -exp(i α sin s) conj(b(s))`,
    any `IsSpinorSolution (complexBishopCurvature (twoParamFamily κ₀ α hκ)) a b`
    satisfies the exact `HasDerivAt` hypotheses of `twoParam_spinor_elim_second_order`. -/
theorem twoParam_spinor_gauge_bridge (κ₀ α : ℝ) (hκ : 0 < κ₀)
    (a b : ℝ → ℂ)
    (hsol : IsSpinorSolution (complexBishopCurvature (twoParamFamily κ₀ α hκ)) a b) :
    let φ₁ : ℝ → ℂ := fun s =>
      Complex.exp (-Complex.I * (α : ℂ) * (Real.sin s : ℂ)) * a s
    let φ₂ : ℝ → ℂ := fun s =>
      -Complex.exp (Complex.I * (α : ℂ) * (Real.sin s : ℂ)) * starRingEnd ℂ (b s)
    (∀ s : ℝ, HasDerivAt φ₁
      (-(Complex.I / 2) * (2 * (α : ℂ) * (Real.cos s : ℂ)) * φ₁ s + ((κ₀ : ℂ) / 2) * φ₂ s) s) ∧
    (∀ s : ℝ, HasDerivAt φ₂
      (-((κ₀ : ℂ) / 2) * φ₁ s + (Complex.I / 2) * (2 * (α : ℂ) * (Real.cos s : ℂ)) * φ₂ s) s) := by
  rcases hsol with ⟨_, _, _, ha_deriv, hb_deriv⟩
  have hψ_eq := complexBishopCurvature_twoParamFamily κ₀ α hκ
  dsimp only
  constructor
  · intro s
    have hsin : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) (Real.cos s : ℂ) s := by
      simpa using (Real.hasDerivAt_sin s).ofReal_comp
    have hexp_neg : HasDerivAt
        (fun t : ℝ => Complex.exp (-Complex.I * (α : ℂ) * (Real.sin t : ℂ)))
        (Complex.exp (-Complex.I * (α : ℂ) * (Real.sin s : ℂ)) *
          (-Complex.I * (α : ℂ) * (Real.cos s : ℂ))) s :=
      (hsin.const_mul (-Complex.I * (α : ℂ))).cexp
    have hprod := hexp_neg.mul (ha_deriv s)
    convert hprod using 1
    rw [hψ_eq]
    unfold twoParamBishopCurvature
    have hexp_mul :
        Complex.exp (-Complex.I * (α : ℂ) * (Real.sin s : ℂ)) *
          Complex.exp (2 * Complex.I * (α : ℂ) * (Real.sin s : ℂ)) =
        Complex.exp (Complex.I * (α : ℂ) * (Real.sin s : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc
      -(Complex.I / 2) * (2 * (α : ℂ) * (Real.cos s : ℂ)) *
          (Complex.exp (-Complex.I * (α : ℂ) * (Real.sin s : ℂ)) * a s) +
        (κ₀ : ℂ) / 2 *
          (-Complex.exp (Complex.I * (α : ℂ) * (Real.sin s : ℂ)) * starRingEnd ℂ (b s))
          = Complex.exp (-Complex.I * (α : ℂ) * (Real.sin s : ℂ)) *
              (-Complex.I * (α : ℂ) * (Real.cos s : ℂ)) * a s +
            -(1 / 2 : ℂ) * (κ₀ : ℂ) *
              Complex.exp (Complex.I * (α : ℂ) * (Real.sin s : ℂ)) * starRingEnd ℂ (b s) := by
        ring
      _ = Complex.exp (-Complex.I * (α : ℂ) * (Real.sin s : ℂ)) *
            (-Complex.I * (α : ℂ) * (Real.cos s : ℂ)) * a s +
          Complex.exp (-Complex.I * (α : ℂ) * (Real.sin s : ℂ)) *
            (-(1 / 2 : ℂ) * ((κ₀ : ℂ) *
              Complex.exp (2 * Complex.I * (α : ℂ) * (Real.sin s : ℂ))) *
              starRingEnd ℂ (b s)) := by
        rw [← hexp_mul]
        ring
  · intro s
    have hsin : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) (Real.cos s : ℂ) s := by
      simpa using (Real.hasDerivAt_sin s).ofReal_comp
    have hexp_pos : HasDerivAt
        (fun t : ℝ => -Complex.exp (Complex.I * (α : ℂ) * (Real.sin t : ℂ)))
        (-(Complex.exp (Complex.I * (α : ℂ) * (Real.sin s : ℂ)) *
          (Complex.I * (α : ℂ) * (Real.cos s : ℂ)))) s :=
      ((hsin.const_mul (Complex.I * (α : ℂ))).cexp).neg
    have hb_conj : HasDerivAt (fun t : ℝ => starRingEnd ℂ (b t))
        (starRingEnd ℂ ((1 / 2 : ℂ) *
          complexBishopCurvature (twoParamFamily κ₀ α hκ) s * starRingEnd ℂ (a s))) s :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hb_deriv s)
    have hprod := hexp_pos.mul hb_conj
    convert hprod using 1
    rw [hψ_eq]
    unfold twoParamBishopCurvature
    have hconj_psi :
        starRingEnd ℂ ((1 / 2 : ℂ) *
          ((κ₀ : ℂ) * Complex.exp (2 * Complex.I * (α : ℂ) * (Real.sin s : ℂ))) *
          starRingEnd ℂ (a s)) =
        (1 / 2 : ℂ) * ((κ₀ : ℂ) *
          Complex.exp (-2 * Complex.I * (α : ℂ) * (Real.sin s : ℂ))) * a s := by
      simp only [map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal,
        RingHomCompTriple.comp_apply, RingHom.id_apply, ← Complex.exp_conj]
      congr 2
      congr 1
      simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
      ring_nf
    rw [hconj_psi]
    have hexp_mul :
        Complex.exp (Complex.I * (α : ℂ) * (Real.sin s : ℂ)) *
          Complex.exp (-2 * Complex.I * (α : ℂ) * (Real.sin s : ℂ)) =
        Complex.exp (-Complex.I * (α : ℂ) * (Real.sin s : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc
      -((κ₀ : ℂ) / 2) * (Complex.exp (-Complex.I * (α : ℂ) * (Real.sin s : ℂ)) * a s) +
        Complex.I / 2 * (2 * (α : ℂ) * (Real.cos s : ℂ)) *
          (-Complex.exp (Complex.I * (α : ℂ) * (Real.sin s : ℂ)) * starRingEnd ℂ (b s))
          = -(Complex.exp (Complex.I * (α : ℂ) * (Real.sin s : ℂ)) *
              (Complex.I * (α : ℂ) * (Real.cos s : ℂ))) * starRingEnd ℂ (b s) +
            -(1 / 2 : ℂ) * (κ₀ : ℂ) *
              Complex.exp (-Complex.I * (α : ℂ) * (Real.sin s : ℂ)) * a s := by
        ring
      _ = -(Complex.exp (Complex.I * (α : ℂ) * (Real.sin s : ℂ)) *
              (Complex.I * (α : ℂ) * (Real.cos s : ℂ))) * starRingEnd ℂ (b s) +
            -Complex.exp (Complex.I * (α : ℂ) * (Real.sin s : ℂ)) *
              ((1 / 2 : ℂ) * ((κ₀ : ℂ) *
                Complex.exp (-2 * Complex.I * (α : ℂ) * (Real.sin s : ℂ))) * a s) := by
        rw [← hexp_mul]
        ring

/-- Corollary closing the complete bridge from `IsSpinorSolution` directly into
    `twoParam_spinor_elim_second_order`. -/
theorem twoParam_spinor_gauge_second_order (κ₀ α : ℝ) (hκ : 0 < κ₀)
    (a b : ℝ → ℂ)
    (hsol : IsSpinorSolution (complexBishopCurvature (twoParamFamily κ₀ α hκ)) a b) (s : ℝ) :
    let φ₁ : ℝ → ℂ := fun t =>
      Complex.exp (-Complex.I * (α : ℂ) * (Real.sin t : ℂ)) * a t
    deriv (deriv φ₁) s +
      (((κ₀ : ℂ) ^ 2 + (2 * (α : ℂ) * (Real.cos s : ℂ)) ^ 2) / 4 +
        (Complex.I / 2) * (-2 * (α : ℂ) * (Real.sin s : ℂ))) * φ₁ s = 0 := by
  have ⟨hφ₁, hφ₂⟩ := twoParam_spinor_gauge_bridge κ₀ α hκ a b hsol
  exact twoParam_spinor_elim_second_order (κ₀ : ℂ) (α : ℂ) _ _ hφ₁ hφ₂ s

-- ============================================================================
-- 5. GAP-F09: Lipschitz / C^{1,1} Regularity of Carathéodory Spinors for Bounded ψ
-- ============================================================================

private lemma norm_le_one_of_isSU2 {a b : ℂ} (h : IsSU2 (su2Matrix a b)) :
    ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 := by
  have h1 := normSq_add_eq_one_of_isSU2 h
  have ha_sq : ‖a‖ ^ 2 ≤ 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg b.re, sq_nonneg b.im]
  have hb_sq : ‖b‖ ^ 2 ≤ 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg a.re, sq_nonneg a.im]
  exact ⟨by nlinarith [norm_nonneg a], by nlinarith [norm_nonneg b]⟩

private lemma bishop_psi_integrableOn {L : ℝ} (B : BishopCurvatureData L) :
    IntegrableOn B.ψ (Set.Icc 0 L) volume := by
  have h1 : IntegrableOn (fun s => (B.k₁ s : ℂ)) (Set.Icc 0 L) volume :=
    Complex.ofRealCLM.integrable_comp B.hk₁_int
  have h2 : IntegrableOn (fun s => Complex.I * (B.k₂ s : ℂ)) (Set.Icc 0 L) volume :=
    (Complex.ofRealCLM.integrable_comp B.hk₂_int).const_mul Complex.I
  exact h1.add h2

private lemma bishop_psi_mul_intervalIntegrable {L : ℝ} (B : BishopCurvatureData L)
    (f : ℝ → ℂ) (hf_cont : ContinuousOn f (Set.Icc 0 L))
    (hf_le : ∀ u ∈ Set.Icc 0 L, ‖f u‖ ≤ 1)
    {s t : ℝ} (hs : s ∈ Set.Icc 0 L) (ht : t ∈ Set.Icc 0 L) :
    IntervalIntegrable (fun u => B.ψ u * f u) volume s t := by
  have hψ_int : Integrable B.ψ (volume.restrict (Set.Icc 0 L)) := bishop_psi_integrableOn B
  have hmul_Icc : IntegrableOn (fun u => B.ψ u * f u) (Set.Icc 0 L) volume := by
    have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 L)) :=
      hf_cont.aestronglyMeasurable measurableSet_Icc
    refine Integrable.mono' hψ_int.norm (hψ_int.aestronglyMeasurable.mul hf_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    calc
      ‖B.ψ u * f u‖ = ‖B.ψ u‖ * ‖f u‖ := norm_mul _ _
      _ ≤ ‖B.ψ u‖ * 1 := mul_le_mul_of_nonneg_left (hf_le u hu) (norm_nonneg _)
      _ = ‖B.ψ u‖ := mul_one _
  have hsub : Set.uIoc s t ⊆ Set.Icc 0 L :=
    Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hs ht)
  exact intervalIntegrable_iff.mpr (hmul_Icc.mono_set hsub)

/-- **GAP-F09 (`spinor_caratheodory_C11_of_bounded`):**
    If `(a, b)` is a Carathéodory spinor solution on `[0, L]` for `B : BishopCurvatureData L`
    and `‖B.ψ s‖ ≤ M` for all `s ∈ [0, L]` (`0 ≤ M`), then `a`, `b`, and the unit tangent
    `s ↦ spinorTangent (a s) (b s)` are Lipschitz on `[0, L]` with explicit constants
    `M / 2`, `M / 2`, and `2 * M`. -/
theorem spinor_caratheodory_C11_of_bounded {L : ℝ} (B : BishopCurvatureData L)
    (a b : ℝ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hsol : IsSpinorCaratheodorySolution L B.ψ a b)
    (hbound : ∀ s ∈ Set.Icc 0 L, ‖B.ψ s‖ ≤ M) :
    LipschitzOnWith ⟨M / 2, by positivity⟩ a (Set.Icc 0 L) ∧
    LipschitzOnWith ⟨M / 2, by positivity⟩ b (Set.Icc 0 L) ∧
    LipschitzOnWith ⟨2 * M, by positivity⟩
      (fun s => spinorTangent (a s) (b s)) (Set.Icc 0 L) := by
  rcases hsol with ⟨_, _, ha_cont, hb_cont, hsu2, ha_int, hb_int⟩
  have hconj_b_cont : ContinuousOn (fun u => starRingEnd ℂ (b u)) (Set.Icc 0 L) :=
    Complex.continuous_conj.comp_continuousOn hb_cont
  have hconj_a_cont : ContinuousOn (fun u => starRingEnd ℂ (a u)) (Set.Icc 0 L) :=
    Complex.continuous_conj.comp_continuousOn ha_cont
  have hconj_b_le : ∀ u ∈ Set.Icc 0 L, ‖starRingEnd ℂ (b u)‖ ≤ 1 := by
    intro u hu; rw [Complex.norm_conj]; exact (norm_le_one_of_isSU2 (hsu2 u hu)).2
  have hconj_a_le : ∀ u ∈ Set.Icc 0 L, ‖starRingEnd ℂ (a u)‖ ≤ 1 := by
    intro u hu; rw [Complex.norm_conj]; exact (norm_le_one_of_isSU2 (hsu2 u hu)).1
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_refl 0, le_of_lt B.hL⟩
  have ha_lip_dist : ∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L,
      ‖a t - a s‖ ≤ (M / 2) * |t - s| := by
    intro s hs t ht
    rw [ha_int t ht, ha_int s hs]
    have hdiff :
        (1 - (1 / 2 : ℂ) * ∫ u in (0 : ℝ)..t, B.ψ u * starRingEnd ℂ (b u)) -
        (1 - (1 / 2 : ℂ) * ∫ u in (0 : ℝ)..s, B.ψ u * starRingEnd ℂ (b u)) =
        -(1 / 2 : ℂ) * ∫ u in s..t, B.ψ u * starRingEnd ℂ (b u) := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (bishop_psi_mul_intervalIntegrable B _ hconj_b_cont hconj_b_le h0_mem hs)
        (bishop_psi_mul_intervalIntegrable B _ hconj_b_cont hconj_b_le hs ht)
      rw [← hadj]
      ring
    rw [hdiff, norm_mul, norm_neg, one_div, norm_inv, Complex.norm_ofNat]
    have hbd : ‖∫ u in s..t, B.ψ u * starRingEnd ℂ (b u)‖ ≤ M * |t - s| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro u hu
      have hu_Icc : u ∈ Set.Icc 0 L := (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hs ht)) hu
      calc
        ‖B.ψ u * starRingEnd ℂ (b u)‖ = ‖B.ψ u‖ * ‖starRingEnd ℂ (b u)‖ := norm_mul _ _
        _ ≤ M * 1 := mul_le_mul (hbound u hu_Icc) (hconj_b_le u hu_Icc) (norm_nonneg _) hM
        _ = M := mul_one M
    nlinarith
  have hb_lip_dist : ∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L,
      ‖b t - b s‖ ≤ (M / 2) * |t - s| := by
    intro s hs t ht
    rw [hb_int t ht, hb_int s hs]
    have hdiff :
        (1 / 2 : ℂ) * (∫ u in (0 : ℝ)..t, B.ψ u * starRingEnd ℂ (a u)) -
        (1 / 2 : ℂ) * (∫ u in (0 : ℝ)..s, B.ψ u * starRingEnd ℂ (a u)) =
        (1 / 2 : ℂ) * ∫ u in s..t, B.ψ u * starRingEnd ℂ (a u) := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (bishop_psi_mul_intervalIntegrable B _ hconj_a_cont hconj_a_le h0_mem hs)
        (bishop_psi_mul_intervalIntegrable B _ hconj_a_cont hconj_a_le hs ht)
      rw [← hadj]
      ring
    rw [hdiff, norm_mul, one_div, norm_inv, Complex.norm_ofNat]
    have hbd : ‖∫ u in s..t, B.ψ u * starRingEnd ℂ (a u)‖ ≤ M * |t - s| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro u hu
      have hu_Icc : u ∈ Set.Icc 0 L := (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hs ht)) hu
      calc
        ‖B.ψ u * starRingEnd ℂ (a u)‖ = ‖B.ψ u‖ * ‖starRingEnd ℂ (a u)‖ := norm_mul _ _
        _ ≤ M * 1 := mul_le_mul (hbound u hu_Icc) (hconj_a_le u hu_Icc) (norm_nonneg _) hM
        _ = M := mul_one M
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro t ht s hs
    simpa [dist_eq_norm, Real.dist_eq] using ha_lip_dist s hs t ht
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro t ht s hs
    simpa [dist_eq_norm, Real.dist_eq] using hb_lip_dist s hs t ht
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro t ht s hs
    rw [dist_pi_le_iff (by positivity)]
    intro i
    have ha_t := (norm_le_one_of_isSU2 (hsu2 t ht)).1
    have hb_t := (norm_le_one_of_isSU2 (hsu2 t ht)).2
    have ha_s := (norm_le_one_of_isSU2 (hsu2 s hs)).1
    have hb_s := (norm_le_one_of_isSU2 (hsu2 s hs)).2
    have hda := ha_lip_dist s hs t ht
    have hdb := hb_lip_dist s hs t ht
    have hprod_diff :
        ‖starRingEnd ℂ (a t) * b t - starRingEnd ℂ (a s) * b s‖ ≤ M * |t - s| := by
      have hsplit :
          starRingEnd ℂ (a t) * b t - starRingEnd ℂ (a s) * b s =
          starRingEnd ℂ (a t - a s) * b t + starRingEnd ℂ (a s) * (b t - b s) := by
        rw [map_sub]; ring
      rw [hsplit]
      calc
        ‖starRingEnd ℂ (a t - a s) * b t + starRingEnd ℂ (a s) * (b t - b s)‖
            ≤ ‖starRingEnd ℂ (a t - a s) * b t‖ + ‖starRingEnd ℂ (a s) * (b t - b s)‖ :=
          norm_add_le _ _
        _ = ‖a t - a s‖ * ‖b t‖ + ‖a s‖ * ‖b t - b s‖ := by
          simp only [norm_mul, Complex.norm_conj]
        _ ≤ ‖a t - a s‖ * 1 + 1 * ‖b t - b s‖ := by
          gcongr
        _ ≤ (M / 2) * |t - s| + (M / 2) * |t - s| := by linarith
        _ = M * |t - s| := by ring
    match i with
    | 0 =>
      simp only [spinorTangent, Matrix.cons_val_zero, Real.dist_eq, ← Complex.sq_norm,
        NNReal.coe_mk]
      have hdiff_eq :
          (‖a t‖ ^ 2 - ‖b t‖ ^ 2) - (‖a s‖ ^ 2 - ‖b s‖ ^ 2) =
          (‖a t‖ - ‖a s‖) * (‖a t‖ + ‖a s‖) - (‖b t‖ - ‖b s‖) * (‖b t‖ + ‖b s‖) := by ring
      rw [hdiff_eq]
      have h1 : |(‖a t‖ - ‖a s‖) * (‖a t‖ + ‖a s‖)| ≤ 2 * ‖a t - a s‖ := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖a t‖ + ‖a s‖)]
        have htri : |‖a t‖ - ‖a s‖| ≤ ‖a t - a s‖ := abs_norm_sub_norm_le (a t) (a s)
        calc
          |‖a t‖ - ‖a s‖| * (‖a t‖ + ‖a s‖) ≤ ‖a t - a s‖ * 2 :=
            mul_le_mul htri (by linarith) (by positivity) (norm_nonneg _)
          _ = 2 * ‖a t - a s‖ := mul_comm _ _
      have h2 : |(‖b t‖ - ‖b s‖) * (‖b t‖ + ‖b s‖)| ≤ 2 * ‖b t - b s‖ := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖b t‖ + ‖b s‖)]
        have htri : |‖b t‖ - ‖b s‖| ≤ ‖b t - b s‖ := abs_norm_sub_norm_le (b t) (b s)
        calc
          |‖b t‖ - ‖b s‖| * (‖b t‖ + ‖b s‖) ≤ ‖b t - b s‖ * 2 :=
            mul_le_mul htri (by linarith) (by positivity) (norm_nonneg _)
          _ = 2 * ‖b t - b s‖ := mul_comm _ _
      have hsub := abs_sub ((‖a t‖ - ‖a s‖) * (‖a t‖ + ‖a s‖))
        ((‖b t‖ - ‖b s‖) * (‖b t‖ + ‖b s‖))
      linarith
    | 1 =>
      simp only [spinorTangent, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons,
        Real.dist_eq, NNReal.coe_mk]
      have hre : |2 * (starRingEnd ℂ (a t) * b t).re - 2 * (starRingEnd ℂ (a s) * b s).re| =
          2 * |(starRingEnd ℂ (a t) * b t - starRingEnd ℂ (a s) * b s).re| := by
        rw [Complex.sub_re, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hre]
      have hre_le := Complex.abs_re_le_norm (starRingEnd ℂ (a t) * b t - starRingEnd ℂ (a s) * b s)
      linarith
    | 2 =>
      simp only [spinorTangent, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Real.dist_eq, NNReal.coe_mk]
      have him : |2 * (starRingEnd ℂ (a t) * b t).im - 2 * (starRingEnd ℂ (a s) * b s).im| =
          2 * |(starRingEnd ℂ (a t) * b t - starRingEnd ℂ (a s) * b s).im| := by
        rw [Complex.sub_im, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [him]
      have him_le := Complex.abs_im_le_norm (starRingEnd ℂ (a t) * b t - starRingEnd ℂ (a s) * b s)
      linarith

-- ============================================================================
-- 6. GAP-F12: Moment / Fourier Functional Non-Algebraicity
-- ============================================================================

/-- Total curvature moment `∫₀^{2π} κ(s) ds` for `2π`-periodic Frenet data. -/
noncomputable def totalCurvatureMoment (D : CurvatureTorsionData (2 * Real.pi)) : ℝ :=
  ∫ s in (0 : ℝ)..(2 * Real.pi), D.κ s

/-- First cosine Fourier coefficient of torsion `∫₀^{2π} τ(s) cos(s) ds`. -/
noncomputable def firstTorsionCosFourier (D : CurvatureTorsionData (2 * Real.pi)) : ℝ :=
  ∫ s in (0 : ℝ)..(2 * Real.pi), D.τ s * Real.cos s

/-- Pair of first moment / Fourier functionals `(∫₀^{2π} κ, ∫₀^{2π} τ cos)`. -/
noncomputable def momentFourierPair (D : CurvatureTorsionData (2 * Real.pi)) : Fin 2 → ℝ :=
  ![totalCurvatureMoment D, firstTorsionCosFourier D]

/-- Exact evaluation `∫₀^{2π} κ(s) ds = 2π κ₀` on `twoParamFamily`. -/
lemma totalCurvatureMoment_twoParam (κ₀ α : ℝ) (hκ : 0 < κ₀) :
    totalCurvatureMoment (twoParamFamily κ₀ α hκ) = 2 * Real.pi * κ₀ := by
  unfold totalCurvatureMoment twoParamFamily
  simp

/-- Exact evaluation `∫₀^{2π} τ(s) cos(s) ds = 2π α` on `twoParamFamily`. -/
lemma firstTorsionCosFourier_twoParam (κ₀ α : ℝ) (hκ : 0 < κ₀) :
    firstTorsionCosFourier (twoParamFamily κ₀ α hκ) = 2 * Real.pi * α := by
  unfold firstTorsionCosFourier twoParamFamily
  dsimp only
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ => α * (t + Real.sin t * Real.cos t))
        (2 * α * Real.cos s * Real.cos s) s := by
    intro s _
    have hsc : HasDerivAt (fun t : ℝ => Real.sin t * Real.cos t)
        (Real.cos s * Real.cos s + Real.sin s * (-Real.sin s)) s :=
      (Real.hasDerivAt_sin s).mul (Real.hasDerivAt_cos s)
    have hsum := ((hasDerivAt_id s).add hsc).const_mul α
    convert hsum using 1
    linear_combination α * Real.cos_sq_add_sin_sq s
  have hint : IntervalIntegrable (fun t : ℝ => 2 * α * Real.cos t * Real.cos t)
      volume 0 (2 * Real.pi) :=
    ((continuous_const.mul Real.continuous_cos).mul Real.continuous_cos).intervalIntegrable
      0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [Real.sin_two_pi]
  ring

/-- Pullback of a polynomial in the moment/Fourier functionals to `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def pullbackMomentPoly (P : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.C (2 * Real.pi) * MvPolynomial.X i) P

lemma eval_pullbackMomentPoly (P : MvPolynomial (Fin 2) ℝ) (p : Fin 2 → ℝ) (hκ : 0 < p 0) :
    MvPolynomial.eval (momentFourierPair (twoParamFamily (p 0) (p 1) hκ)) P =
      MvPolynomial.eval p (pullbackMomentPoly P) := by
  unfold pullbackMomentPoly
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp
  | add P₁ P₂ h₁ h₂ =>
    simp [map_add, h₁, h₂]
  | mul_X P₁ i h₁ =>
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.aeval_X, MvPolynomial.eval_C, h₁]
    congr 1
    fin_cases i
    · simp [momentFourierPair, totalCurvatureMoment_twoParam]
    · simp [momentFourierPair, firstTorsionCosFourier_twoParam]

/-- **GAP-F12 (`moments_fourier_non_algebraic`):**
    (1) On `twoParamFamily κ₀ α hκ`, the moment/Fourier functionals evaluate explicitly to
        `∫₀^{2π} κ(s) ds = 2π κ₀` and `∫₀^{2π} τ(s) cos(s) ds = 2π α`;
    (2) Every polynomial in these functionals pulls back to `MvPolynomial (Fin 2) ℝ`;
    (3) No finite polynomial system in `(∫₀^{2π} κ, ∫₀^{2π} τ cos)` characterizes either
        `FrameClosureLocus` or `ClosedCurveLocus`. -/
theorem moments_fourier_non_algebraic :
    (∀ (κ₀ α : ℝ) (hκ : 0 < κ₀),
      totalCurvatureMoment (twoParamFamily κ₀ α hκ) = 2 * Real.pi * κ₀ ∧
      firstTorsionCosFourier (twoParamFamily κ₀ α hκ) = 2 * Real.pi * α) ∧
    (∀ P : MvPolynomial (Fin 2) ℝ, ∃ Q : MvPolynomial (Fin 2) ℝ,
      ∀ (p : Fin 2 → ℝ) (hκ : 0 < p 0),
        MvPolynomial.eval (momentFourierPair (twoParamFamily (p 0) (p 1) hκ)) P =
          MvPolynomial.eval p Q) ∧
    (¬ ∃ S : Finset (MvPolynomial (Fin 2) ℝ),
      ∀ (p : Fin 2 → ℝ) (hκ : 0 < p 0),
        p ∈ FrameClosureLocus ↔
          ∀ P ∈ S, MvPolynomial.eval (momentFourierPair (twoParamFamily (p 0) (p 1) hκ)) P = 0) ∧
    (¬ ∃ S : Finset (MvPolynomial (Fin 2) ℝ),
      ∀ (p : Fin 2 → ℝ) (hκ : 0 < p 0),
        p ∈ ClosedCurveLocus ↔
          ∀ P ∈ S, MvPolynomial.eval (momentFourierPair (twoParamFamily (p 0) (p 1) hκ)) P = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro κ₀ α hκ
    exact ⟨totalCurvatureMoment_twoParam κ₀ α hκ, firstTorsionCosFourier_twoParam κ₀ α hκ⟩
  · intro P
    exact ⟨pullbackMomentPoly P, fun p hκ => eval_pullbackMomentPoly P p hκ⟩
  · rintro ⟨S, hS⟩
    classical
    apply theorem4_non_algebraic
    refine ⟨S.image pullbackMomentPoly, ?_⟩
    ext p
    simp only [Set.mem_setOf_eq, Finset.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    constructor
    · intro hp
      have hκ : 0 < p 0 := (theorem4_frame_closure_locus_char p).mp hp |>.1
      refine ⟨hκ, fun P hP => ?_⟩
      rw [← eval_pullbackMomentPoly P p hκ]
      exact (hS p hκ).mp hp P hP
    · rintro ⟨hκ, hall⟩
      apply (hS p hκ).mpr
      intro P hP
      rw [eval_pullbackMomentPoly P p hκ]
      exact hall P hP
  · rintro ⟨S, hS⟩
    classical
    apply theorem_se3_closedCurveLocus_non_algebraic
    refine ⟨S.image pullbackMomentPoly, ?_⟩
    intro p hκ
    simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    rw [hS p hκ]
    constructor
    · intro hall P hP
      rw [← eval_pullbackMomentPoly P p hκ]
      exact hall P hP
    · intro hall P hP
      rw [eval_pullbackMomentPoly P p hκ]
      exact hall P hP

-- ============================================================================
-- 7. GAP-F16: Final Bridges for Theorem 6
-- ============================================================================

/-- `besselJ0 (x : ℂ)` is real for every real `x : ℝ`, i.e. its imaginary part is zero. -/
theorem besselJ0_ofReal_im_zero (x : ℝ) : (besselJ0 (x : ℂ)).im = 0 := by
  unfold besselJ0
  have hcoeff : (1 / (2 * Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcoeff, Complex.im_ofReal_mul]
  have hint : IntervalIntegrable
      (fun s : ℝ => Complex.exp (Complex.I * (x : ℂ) * (Real.sin s : ℂ)))
      volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
  have hcomm := Complex.imCLM.intervalIntegral_comp_comm hint
  have him_eq :
      (∫ s in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (x : ℂ) * (Real.sin s : ℂ))).im =
        ∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin (x * Real.sin s) := by
    simpa only [Complex.imCLM_apply] using hcomm.symm.trans (by
      congr 1; ext s
      have harg : Complex.I * (x : ℂ) * (Real.sin s : ℂ) =
          ((x * Real.sin s : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [Complex.imCLM_apply, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add])
  rw [him_eq]
  have hsym : (∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin (x * Real.sin s)) =
      -(∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin (x * Real.sin s)) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun s => Real.sin (x * Real.sin s)) (2 * Real.pi) (a := (0 : ℝ)) (b := 2 * Real.pi)
    simp only [sub_zero, sub_self] at hsub
    have hneg : (fun s : ℝ => Real.sin (x * Real.sin (2 * Real.pi - s))) =
        fun s : ℝ => -Real.sin (x * Real.sin s) := by
      ext s
      rw [Real.sin_two_pi_sub, mul_neg, Real.sin_neg]
    rw [hneg, intervalIntegral.integral_neg] at hsub
    exact hsub.symm
  have hzero : (∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin (x * Real.sin s)) = 0 := by linarith
  rw [hzero, mul_zero]

/-- `struveH0 (x : ℂ)` is real for every real `x : ℝ`, i.e. its imaginary part is zero. -/
theorem struveH0_ofReal_im_zero (x : ℝ) : (struveH0 (x : ℂ)).im = 0 := by
  unfold struveH0
  have hcoeff : (2 / (Real.pi : ℂ)) = ((2 / Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [hcoeff, Complex.im_ofReal_mul]
  have hint : IntervalIntegrable (fun u : ℝ => Complex.sin ((x : ℂ) * (Real.sin u : ℂ)))
      volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable 0 (Real.pi / 2)
  have hcomm := Complex.imCLM.intervalIntegral_comp_comm hint
  have him_eq :
      (∫ u in (0 : ℝ)..(Real.pi / 2), Complex.sin ((x : ℂ) * (Real.sin u : ℂ))).im = 0 := by
    rw [← Complex.imCLM_apply, ← hcomm]
    have hfun : (fun u : ℝ => Complex.imCLM (Complex.sin ((x : ℂ) * (Real.sin u : ℂ)))) =
        fun _ => (0 : ℝ) := by
      ext u
      have harg : (x : ℂ) * (Real.sin u : ℂ) = ((x * Real.sin u : ℝ) : ℂ) := by push_cast; rfl
      rw [Complex.imCLM_apply, harg, ← Complex.ofReal_sin, Complex.ofReal_im]
    rw [hfun]
    simp
  rw [him_eq, mul_zero]

/-- `struveH0` does not lie in the kernel of the homogeneous Bessel order-0 operator
    `z y''(z) + y'(z) + z y(z) = 0`. -/
theorem struveH0_not_in_homog_bessel_kernel (y : ℂ → ℂ)
    (hy : ∀ z : ℂ, z * deriv (deriv y) z + deriv y z + z * y z = 0) :
    struveH0 ≠ y := by
  intro heq
  have h1 := struveH0_satisfies_inhom_bessel_ode 1
  rw [heq] at h1
  have h0 := hy 1
  rw [h0] at h1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hne : (2 / (Real.pi : ℂ)) ≠ 0 := div_ne_zero (by norm_num) hpi
  exact hne h1.symm

/-- Exact identification of `twoParamDisp κ₀ α` with the geometric Frenet displacement
    `γ (2π) - γ 0` of any normalized Frenet-Serret solution `(γ, F)` of `twoParamFamily`. -/
theorem twoParamDisp_eq_frenet_displacement (κ₀ α : ℝ) (hκ : 0 < κ₀)
    (γ : ℝ → Fin 3 → ℝ) (F : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hFS : IsFrenetSolution (twoParamFamily κ₀ α hκ) γ F) :
    twoParamDisp κ₀ α = γ (2 * Real.pi) - γ 0 := by
  let D := twoParamFamily κ₀ α hκ
  let B := frenetToBishopData D
  have hψ_eq : complexBishopCurvature D = twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ) :=
    complexBishopCurvature_twoParamFamily κ₀ α hκ
  have hB_psi : B.ψ = complexBishopCurvature D := frenetToBishopData_psi D
  -- Step 1: Gauge-transform the Frenet frame F to the Bishop frame F_B.
  let F_B : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun s => F s * bishopHolonomyMatrix (-bishopPhase D.τ s)
  have hFB_sol : IsBishopSolution B γ F_B := gauge_frenet_to_bishop D hFS
  rcases hFB_sol with ⟨hFB0, _, hFB_SO3, hFB_deriv, hγ_deriv⟩
  -- Step 2: The Chen spinor pair (twoParamA, twoParamB) solves IsSpinorSolution for B.ψ.
  have hspin : IsSpinorSolution (complexBishopCurvature D) (twoParamA κ₀ α) (twoParamB κ₀ α) := by
    have hchen := theorem3_chen_classical_frenet (2 * Real.pi) D
    simpa only [twoParamA, twoParamB, hψ_eq] using hchen
  rcases hspin with ⟨ha0, hb0, hsu2, ha_deriv, hb_deriv⟩
  -- Step 3: Lift (twoParamA, twoParamB) to SO(3) via spinorToSO3; it satisfies the same Bishop ODE.
  let F_S : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun s => spinorToSO3 (twoParamA κ₀ α s) (twoParamB κ₀ α s)
  have hFS0 : F_S 0 = 1 := by
    dsimp only [F_S]
    rw [ha0, hb0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spinorToSO3]
  have hFS_SO3 : ∀ s, IsSO3 (F_S s) := fun s => isSO3_spinorToSO3 (hsu2 s)
  have hFS_deriv : ∀ s, HasDerivAt F_S (F_S s * bishopMatrix (B.k₁ s) (B.k₂ s)) s := by
    intro s
    have hcomp : complexCurvature B.k₁ B.k₂ s = complexBishopCurvature D s :=
      congrFun hB_psi s
    have ha' : HasDerivAt (twoParamA κ₀ α)
        (-(1 / 2 : ℂ) * complexCurvature B.k₁ B.k₂ s * starRingEnd ℂ (twoParamB κ₀ α s)) s := by
      rw [hcomp]; exact ha_deriv s
    have hb' : HasDerivAt (twoParamB κ₀ α)
        ((1 / 2 : ℂ) * complexCurvature B.k₁ B.k₂ s * starRingEnd ℂ (twoParamA κ₀ α s)) s := by
      rw [hcomp]; exact hb_deriv s
    exact hasDerivAt_spinorToSO3 ha' hb'
  -- Step 4: Classical Bishop ODE uniqueness: F_B(s) * F_S(s)ᵀ = 1, hence F_B = F_S.
  have hFB_eq_FS : ∀ s, F_B s = F_S s := by
    have hGconst : ∀ s, F_B s * (F_S s).transpose = 1 := by
      have hGderiv0 : ∀ i j s,
          HasDerivAt (fun t => (F_B t * (F_S t).transpose) i j) 0 s := by
        intro i j s
        have hFST : HasDerivAt (fun t => (F_S t).transpose)
            ((F_S s * bishopMatrix (B.k₁ s) (B.k₂ s)).transpose) s := by
          apply hasDerivAt_matrix_of_entries
          intro r c
          exact hasDerivAt_matrix_entry (hFS_deriv s) c r
        have hG := hasDerivAt_matrix_mul (hFB_deriv s) hFST
        have hzero :
            (F_B s * bishopMatrix (B.k₁ s) (B.k₂ s)) * (F_S s).transpose +
              F_B s * (F_S s * bishopMatrix (B.k₁ s) (B.k₂ s)).transpose = 0 := by
          rw [Matrix.transpose_mul, bishopMatrix_transpose]
          simp [Matrix.mul_assoc]
        rw [hzero] at hG
        exact hasDerivAt_matrix_entry hG i j
      intro s
      ext i j
      have hconst := is_const_of_deriv_eq_zero
        (fun t => (hGderiv0 i j t).differentiableAt)
        (fun t => (hGderiv0 i j t).deriv) s 0
      simpa [hFB0, hFS0] using hconst
    intro s
    calc
      F_B s = F_B s * 1 := (Matrix.mul_one _).symm
      _ = F_B s * ((F_S s).transpose * F_S s) := by rw [(hFS_SO3 s).1]
      _ = (F_B s * (F_S s).transpose) * F_S s := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * F_S s := by rw [hGconst s]
      _ = F_S s := Matrix.one_mul _
  -- Step 5: Integrate γ'(s) = F_B(s) e₁ = spinorTangent (a s) (b s) over [0, 2π].
  ext i
  have hcol : ∀ s : ℝ, F_B s i 0 = spinorTangent (twoParamA κ₀ α s) (twoParamB κ₀ α s) i := by
    intro s
    rw [hFB_eq_FS s]
    fin_cases i <;> rfl
  have hFB_cont : Continuous (fun s => F_B s i 0) :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_matrix_entry (hFB_deriv s) i 0).continuousAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hγ_deriv s i) (hFB_cont.intervalIntegrable 0 (2 * Real.pi))
  simp only [twoParamDisp, Pi.sub_apply]
  rw [← hftc]
  congr 1
  ext s
  exact (hcol s).symm

/-- **GAP-F16 (`theorem6_final_bridges`):**
    Bundled final bridges for Theorem 6:
    (1) `(besselJ0 (2 * α : ℂ)).im = 0` and `(struveH0 (2 * α : ℂ)).im = 0` for all `α : ℝ`;
    (2) `struveH0` is not in the kernel of the homogeneous Bessel order-0 operator;
    (3) `twoParamDisp κ₀ α = γ (2π) - γ 0` for any normalized Frenet solution `(γ, F)` of
        `twoParamFamily κ₀ α hκ`. -/
theorem theorem6_final_bridges :
    (∀ α : ℝ, (besselJ0 (2 * α : ℂ)).im = 0 ∧ (struveH0 (2 * α : ℂ)).im = 0) ∧
    (∀ y : ℂ → ℂ, (∀ z : ℂ, z * deriv (deriv y) z + deriv y z + z * y z = 0) → struveH0 ≠ y) ∧
    (∀ (κ₀ α : ℝ) (hκ : 0 < κ₀) (γ : ℝ → Fin 3 → ℝ) (F : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
      IsFrenetSolution (twoParamFamily κ₀ α hκ) γ F →
      twoParamDisp κ₀ α = γ (2 * Real.pi) - γ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α
    have h2α : (2 * (α : ℂ)) = ((2 * α : ℝ) : ℂ) := by push_cast; rfl
    rw [h2α]
    exact ⟨besselJ0_ofReal_im_zero (2 * α), struveH0_ofReal_im_zero (2 * α)⟩
  · intro y hy
    exact struveH0_not_in_homog_bessel_kernel y hy
  · intro κ₀ α hκ γ F hFS
    exact twoParamDisp_eq_frenet_displacement κ₀ α hκ γ F hFS

-- ============================================================================
-- Axiom Verification for all 7 Category A (Part 1) Theorems
-- ============================================================================


end DG26.ProofCategoryAPart1
