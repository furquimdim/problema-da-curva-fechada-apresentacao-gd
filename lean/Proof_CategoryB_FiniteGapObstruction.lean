import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open scoped BigOperators
open Complex Real MeasureTheory intervalIntegral

namespace DG26.ProofCategoryBFiniteGapObstruction

/-- The 2-parameter Hasimoto filament wave function `ψ(s) = κ₀ * exp(2 i α sin s)`. -/
noncomputable def twoParamPsi (κ₀ α : ℝ) (s : ℝ) : ℂ :=
  (κ₀ : ℂ) * Complex.exp (2 * Complex.I * (α : ℂ) * (Real.sin s : ℂ))

/-- Recursive Laurent coefficients `a_{n,k}` satisfying
`iteratedDeriv n (twoParamPsi κ₀ α) s = twoParamPsi κ₀ α s * ∑ k ∈ [-n, n], a_{n,k} e^{i k s}`. -/
noncomputable def laurentCoeff (α : ℝ) : ℕ → ℤ → ℂ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k =>
      (Complex.I * (k : ℂ)) * laurentCoeff α n k +
      (Complex.I * (α : ℂ)) * (laurentCoeff α n (k - 1) + laurentCoeff α n (k + 1))

/-- The support of `laurentCoeff α n` is contained in `[-n, n]`. -/
theorem laurentCoeff_eq_zero_of_gt (α : ℝ) :
    ∀ (n : ℕ) (k : ℤ), (n : ℤ) < |k| → laurentCoeff α n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    simp only [laurentCoeff, Nat.cast_zero] at hk ⊢
    have hne : k ≠ 0 := by
      intro h0
      subst h0
      simp at hk
    simp [hne]
  | succ n ih =>
    intro k hk
    simp only [laurentCoeff]
    have h1 : (n : ℤ) < |k| := by omega
    have h2 : (n : ℤ) < |k - 1| := by
      have : |k| ≤ |k - 1| + 1 := by
        have := abs_add_le (k - 1) 1
        simpa using this
      omega
    have h3 : (n : ℤ) < |k + 1| := by
      have : |k| ≤ |k + 1| + 1 := by
        have := abs_add_le (k + 1) (-1)
        simpa using this
      omega
    rw [ih k h1, ih (k - 1) h2, ih (k + 1) h3]
    ring

/-- The top Laurent coefficient at `k = n` is `(i α)^n`. -/
theorem laurentCoeff_top (α : ℝ) :
    ∀ n : ℕ, laurentCoeff α n (n : ℤ) = (Complex.I * (α : ℂ)) ^ n := by
  intro n
  induction n with
  | zero =>
    simp [laurentCoeff]
  | succ n ih =>
    simp only [laurentCoeff]
    have h1 : laurentCoeff α n ((n + 1 : ℕ) : ℤ) = 0 := by
      apply laurentCoeff_eq_zero_of_gt
      rw [abs_of_nonneg (by omega)]
      omega
    have h2 : laurentCoeff α n (((n + 1 : ℕ) : ℤ) + 1) = 0 := by
      apply laurentCoeff_eq_zero_of_gt
      rw [abs_of_nonneg (by omega)]
      omega
    have h3 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
    rw [h1, h2, h3, ih]
    ring

private lemma two_mul_cos_eq_exp_add_exp (s : ℝ) :
    (2 : ℂ) * (Real.cos s : ℂ) =
      Complex.exp (Complex.I * (s : ℂ)) + Complex.exp (-(Complex.I * (s : ℂ))) := by
  rw [Complex.ofReal_cos, Complex.cos]
  have h1 : (s : ℂ) * Complex.I = Complex.I * (s : ℂ) := mul_comm _ _
  have h2 : -(s : ℂ) * Complex.I = -(Complex.I * (s : ℂ)) := by ring
  rw [h1, h2]
  ring

private lemma hasDerivAt_twoParamPsi (κ₀ α s : ℝ) :
    HasDerivAt (twoParamPsi κ₀ α)
      (twoParamPsi κ₀ α s *
        (Complex.I * (α : ℂ) *
          (Complex.exp (Complex.I * (s : ℂ)) + Complex.exp (-(Complex.I * (s : ℂ)))))) s := by
  unfold twoParamPsi
  have hsin : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) (Real.cos s : ℂ) s :=
    (Real.hasDerivAt_sin s).ofReal_comp
  have harg : HasDerivAt (fun t : ℝ => 2 * Complex.I * (α : ℂ) * (Real.sin t : ℂ))
      (2 * Complex.I * (α : ℂ) * (Real.cos s : ℂ)) s :=
    hsin.const_mul (2 * Complex.I * (α : ℂ))
  have hexp := harg.cexp
  have hmul := hexp.const_mul (κ₀ : ℂ)
  refine hmul.congr_deriv ?_
  have hcos := two_mul_cos_eq_exp_add_exp s
  calc (κ₀ : ℂ) * (Complex.exp (2 * Complex.I * (α : ℂ) * (Real.sin s : ℂ)) *
          (2 * Complex.I * (α : ℂ) * (Real.cos s : ℂ)))
      = (κ₀ : ℂ) * Complex.exp (2 * Complex.I * (α : ℂ) * (Real.sin s : ℂ)) *
          (Complex.I * (α : ℂ) * ((2 : ℂ) * (Real.cos s : ℂ))) := by ring
    _ = (κ₀ : ℂ) * Complex.exp (2 * Complex.I * (α : ℂ) * (Real.sin s : ℂ)) *
          (Complex.I * (α : ℂ) *
            (Complex.exp (Complex.I * (s : ℂ)) + Complex.exp (-(Complex.I * (s : ℂ))))) := by
        rw [hcos]

private lemma hasDerivAt_cexp_int_mul (k : ℤ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)))
      (Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) * (Complex.I * (k : ℂ))) s := by
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s :=
    (hasDerivAt_id s).ofReal_comp
  have harg : HasDerivAt (fun t : ℝ => Complex.I * (k : ℂ) * (t : ℂ))
      (Complex.I * (k : ℂ) * 1) s :=
    ht.const_mul (Complex.I * (k : ℂ))
  simpa [mul_one] using harg.cexp

private lemma laurent_sum_step (α : ℝ) (n : ℕ) (s : ℝ) :
    ∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
        laurentCoeff α (n + 1) k * Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) =
      Complex.I * (α : ℂ) *
        (Complex.exp (Complex.I * (s : ℂ)) + Complex.exp (-(Complex.I * (s : ℂ)))) *
        (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          laurentCoeff α n k * Complex.exp (Complex.I * (k : ℂ) * (s : ℂ))) +
      ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (Complex.I * (k : ℂ)) * laurentCoeff α n k * Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) := by
  have hsplit :
      ∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
          laurentCoeff α (n + 1) k * Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) =
      (∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
          (Complex.I * (k : ℂ)) * laurentCoeff α n k * Complex.exp (Complex.I * (k : ℂ) * (s : ℂ))) +
      (Complex.I * (α : ℂ)) *
        (∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
          laurentCoeff α n (k - 1) * Complex.exp (Complex.I * (k : ℂ) * (s : ℂ))) +
      (Complex.I * (α : ℂ)) *
        (∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
          laurentCoeff α n (k + 1) * Complex.exp (Complex.I * (k : ℂ) * (s : ℂ))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [laurentCoeff]
    ring
  rw [hsplit]
  have hT0 :
      ∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
          (Complex.I * (k : ℂ)) * laurentCoeff α n k * Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (Complex.I * (k : ℂ)) * laurentCoeff α n k * Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) := by
    symm
    apply Finset.sum_subset
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k _ hkn
      simp only [Finset.mem_Icc] at hkn
      have hgt : (n : ℤ) < |k| := by rw [lt_abs]; omega
      rw [laurentCoeff_eq_zero_of_gt α n k hgt]
      ring
  have hT1 :
      ∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
          laurentCoeff α n (k - 1) * Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) =
      Complex.exp (Complex.I * (s : ℂ)) *
        ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          laurentCoeff α n j * Complex.exp (Complex.I * (j : ℂ) * (s : ℂ)) := by
    rw [Finset.mul_sum]
    have hbij :
        ∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
            laurentCoeff α n (k - 1) * Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) =
        ∑ j ∈ Finset.Icc (-((n + 2 : ℕ) : ℤ)) (n : ℤ),
            Complex.exp (Complex.I * (s : ℂ)) *
              (laurentCoeff α n j * Complex.exp (Complex.I * (j : ℂ) * (s : ℂ))) := by
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk ⊢
        omega
      · intro k₁ _ k₂ _ h
        dsimp at h
        omega
      · intro j hj
        refine ⟨j + 1, ?_, by dsimp; omega⟩
        simp only [Finset.mem_Icc] at hj ⊢
        omega
      · intro k _
        have hk : (k : ℂ) = ((k - 1 : ℤ) : ℂ) + 1 := by push_cast; ring
        have hexp : Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) =
            Complex.exp (Complex.I * (s : ℂ)) *
              Complex.exp (Complex.I * ((k - 1 : ℤ) : ℂ) * (s : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          rw [hk]
          ring
        rw [hexp]
        ring
    rw [hbij]
    symm
    apply Finset.sum_subset
    · intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    · intro j _ hjn
      simp only [Finset.mem_Icc] at hjn
      have hgt : (n : ℤ) < |j| := by rw [lt_abs]; omega
      rw [laurentCoeff_eq_zero_of_gt α n j hgt]
      ring
  have hT2 :
      ∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
          laurentCoeff α n (k + 1) * Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) =
      Complex.exp (-(Complex.I * (s : ℂ))) *
        ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          laurentCoeff α n j * Complex.exp (Complex.I * (j : ℂ) * (s : ℂ)) := by
    rw [Finset.mul_sum]
    have hbij :
        ∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
            laurentCoeff α n (k + 1) * Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) =
        ∑ j ∈ Finset.Icc (-(n : ℤ)) ((n + 2 : ℕ) : ℤ),
            Complex.exp (-(Complex.I * (s : ℂ))) *
              (laurentCoeff α n j * Complex.exp (Complex.I * (j : ℂ) * (s : ℂ))) := by
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk ⊢
        omega
      · intro k₁ _ k₂ _ h
        dsimp at h
        omega
      · intro j hj
        refine ⟨j - 1, ?_, by dsimp; omega⟩
        simp only [Finset.mem_Icc] at hj ⊢
        omega
      · intro k _
        have hk : (k : ℂ) = ((k + 1 : ℤ) : ℂ) - 1 := by push_cast; ring
        have hexp : Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) =
            Complex.exp (-(Complex.I * (s : ℂ))) *
              Complex.exp (Complex.I * ((k + 1 : ℤ) : ℂ) * (s : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          rw [hk]
          ring
        rw [hexp]
        ring
    rw [hbij]
    symm
    apply Finset.sum_subset
    · intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    · intro j _ hjn
      simp only [Finset.mem_Icc] at hjn
      have hgt : (n : ℤ) < |j| := by rw [lt_abs]; omega
      rw [laurentCoeff_eq_zero_of_gt α n j hgt]
      ring
  rw [hT0, hT1, hT2]
  ring

/-- **Theorem 1 (`twoParam_psi_iteratedDeriv_laurent`)**:
Every iterated derivative of `twoParamPsi κ₀ α` is `twoParamPsi κ₀ α` times a finite
trigonometric Laurent polynomial of degree `n` with coefficients `laurentCoeff α n k`. -/
theorem twoParam_psi_iteratedDeriv_laurent (κ₀ α : ℝ) :
    ∀ (n : ℕ) (s : ℝ),
      iteratedDeriv n (twoParamPsi κ₀ α) s =
        twoParamPsi κ₀ α s *
          ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            laurentCoeff α n k * Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) := by
  intro n
  induction n with
  | zero =>
    intro s
    simp [laurentCoeff]
  | succ n ih =>
    intro s
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (twoParamPsi κ₀ α) =
        fun t : ℝ => twoParamPsi κ₀ α t *
          ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            laurentCoeff α n k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) :=
      funext ih
    rw [hfun]
    have hsum : HasDerivAt
        (fun t : ℝ => ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          laurentCoeff α n k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)))
        (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          laurentCoeff α n k *
            (Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) * (Complex.I * (k : ℂ)))) s := by
      exact HasDerivAt.fun_sum (fun k _ => (hasDerivAt_cexp_int_mul k s).const_mul (laurentCoeff α n k))
    have hprod := (hasDerivAt_twoParamPsi κ₀ α s).fun_mul hsum
    rw [hprod.deriv, laurent_sum_step]
    have hsum_eq :
        ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          laurentCoeff α n k *
            (Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) * (Complex.I * (k : ℂ))) =
        ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (Complex.I * (k : ℂ)) * laurentCoeff α n k *
            Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) := by
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hsum_eq]
    ring

private lemma integral_cexp_int_mul (m : ℤ) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (s : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    have hIm : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    rw [integral_exp_mul_complex hIm]
    have h2pi : Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I)
        by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    push_cast at h2pi; simp [h2pi]

private lemma twoParamPsi_ne_zero {κ₀ : ℝ} (hκ : κ₀ ≠ 0) (α s : ℝ) :
    twoParamPsi κ₀ α s ≠ 0 := by
  unfold twoParamPsi
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hκ) (Complex.exp_ne_zero _)

private lemma leading_coeff_zero_of_linear_relation (κ₀ α : ℝ) (hκ : κ₀ ≠ 0) (hα : α ≠ 0)
    (N : ℕ) (c : Fin (N + 1) → ℂ)
    (h : ∀ s : ℝ, ∑ k : Fin (N + 1), c k * iteratedDeriv k.1 (twoParamPsi κ₀ α) s = 0) :
    c (Fin.last N) = 0 := by
  have hpoly : ∀ s : ℝ,
      ∑ k : Fin (N + 1), c k *
        ∑ m ∈ Finset.Icc (-(k.1 : ℤ)) (k.1 : ℤ),
          laurentCoeff α k.1 m * Complex.exp (Complex.I * ((m - (N : ℤ) : ℤ) : ℂ) * (s : ℂ)) = 0 := by
    intro s
    have hs := h s
    have hrew : ∑ k : Fin (N + 1), c k * iteratedDeriv k.1 (twoParamPsi κ₀ α) s =
        twoParamPsi κ₀ α s *
          ∑ k : Fin (N + 1), c k *
            ∑ m ∈ Finset.Icc (-(k.1 : ℤ)) (k.1 : ℤ),
              laurentCoeff α k.1 m * Complex.exp (Complex.I * (m : ℂ) * (s : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [twoParam_psi_iteratedDeriv_laurent]
      ring
    rw [hrew] at hs
    have hsum0 :
        ∑ k : Fin (N + 1), c k *
          ∑ m ∈ Finset.Icc (-(k.1 : ℤ)) (k.1 : ℤ),
            laurentCoeff α k.1 m * Complex.exp (Complex.I * (m : ℂ) * (s : ℂ)) = 0 :=
      (mul_eq_zero.mp hs).resolve_left (twoParamPsi_ne_zero hκ α s)
    have hmul0 := congrArg (· * Complex.exp (-(Complex.I * (N : ℂ) * (s : ℂ)))) hsum0
    simp only [zero_mul] at hmul0
    rw [← hmul0, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [mul_assoc (laurentCoeff α k.1 m), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hint0 :
      ∫ s in (0 : ℝ)..(2 * Real.pi),
        ∑ k : Fin (N + 1), c k *
          ∑ m ∈ Finset.Icc (-(k.1 : ℤ)) (k.1 : ℤ),
            laurentCoeff α k.1 m * Complex.exp (Complex.I * ((m - (N : ℤ) : ℤ) : ℂ) * (s : ℂ)) = 0 := by
    simp_rw [hpoly]
    simp
  have hint_eval :
      ∫ s in (0 : ℝ)..(2 * Real.pi),
        ∑ k : Fin (N + 1), c k *
          ∑ m ∈ Finset.Icc (-(k.1 : ℤ)) (k.1 : ℤ),
            laurentCoeff α k.1 m * Complex.exp (Complex.I * ((m - (N : ℤ) : ℤ) : ℂ) * (s : ℂ)) =
      c (Fin.last N) * ((Complex.I * (α : ℂ)) ^ N * (2 * Real.pi : ℂ)) := by
    rw [intervalIntegral.integral_finset_sum]
    · have hinner : ∀ k : Fin (N + 1),
          (∫ s in (0 : ℝ)..(2 * Real.pi),
            c k * ∑ m ∈ Finset.Icc (-(k.1 : ℤ)) (k.1 : ℤ),
              laurentCoeff α k.1 m * Complex.exp (Complex.I * ((m - (N : ℤ) : ℤ) : ℂ) * (s : ℂ))) =
          if k = Fin.last N then c (Fin.last N) * ((Complex.I * (α : ℂ)) ^ N * (2 * Real.pi : ℂ))
          else 0 := by
        intro k
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum]
        · have hterm : ∀ m ∈ Finset.Icc (-(k.1 : ℤ)) (k.1 : ℤ),
              (∫ s in (0 : ℝ)..(2 * Real.pi),
                laurentCoeff α k.1 m * Complex.exp (Complex.I * ((m - (N : ℤ) : ℤ) : ℂ) * (s : ℂ))) =
              if m = (N : ℤ) then laurentCoeff α k.1 m * (2 * Real.pi : ℂ) else 0 := by
            intro m _
            rw [intervalIntegral.integral_const_mul, integral_cexp_int_mul]
            by_cases hm : m = (N : ℤ)
            · simp [hm]
            · have hsub : m - (N : ℤ) ≠ 0 := sub_ne_zero.mpr hm
              simp [hm, hsub]
          rw [Finset.sum_congr rfl hterm]
          by_cases hk : k = Fin.last N
          · subst hk
            simp only [↓reduceIte, Fin.val_last]
            rw [Finset.sum_ite_eq']
            have hmem : (N : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
              simp only [Finset.mem_Icc]
              omega
            simp only [hmem, ↓reduceIte, laurentCoeff_top]
          · simp only [hk, ↓reduceIte]
            have hnotmem : (N : ℤ) ∉ Finset.Icc (-(k.1 : ℤ)) (k.1 : ℤ) := by
              simp only [Finset.mem_Icc, not_and, not_le]
              intro _
              have hlt : k.1 < N := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.2) (fun h => hk (Fin.ext h))
              omega
            rw [Finset.sum_ite_eq']
            simp [hnotmem]
        · intro m _
          apply Continuous.intervalIntegrable
          fun_prop
      rw [Finset.sum_congr rfl (fun k _ => hinner k)]
      simp
    · intro k _
      apply Continuous.intervalIntegrable
      fun_prop
  rw [hint_eval] at hint0
  have hfactor : (Complex.I * (α : ℂ)) ^ N * (2 * Real.pi : ℂ) ≠ 0 := by
    apply mul_ne_zero
    · exact pow_ne_zero N (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hα))
    · exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact (mul_eq_zero.mp hint0).resolve_right hfactor

/-- **Theorem 2 (`twoParam_psi_linearIndependent_derivs`)**:
For any `κ₀ ≠ 0` and `α ≠ 0`, the derivatives `{ψ, ψ', ..., ψ^{(N)}}` of `twoParamPsi κ₀ α`
are `ℂ`-linearly independent for every `N : ℕ`. -/
theorem twoParam_psi_linearIndependent_derivs (κ₀ α : ℝ) (hκ : κ₀ ≠ 0) (hα : α ≠ 0)
    (N : ℕ) (c : Fin (N + 1) → ℂ)
    (h : ∀ s : ℝ, ∑ k : Fin (N + 1), c k * iteratedDeriv k.1 (twoParamPsi κ₀ α) s = 0) :
    ∀ k : Fin (N + 1), c k = 0 := by
  induction N with
  | zero =>
    intro k
    have h0 := leading_coeff_zero_of_linear_relation κ₀ α hκ hα 0 c h
    have hk : k = Fin.last 0 := Fin.ext (by omega)
    rwa [hk]
  | succ N ih =>
    have hlast := leading_coeff_zero_of_linear_relation κ₀ α hκ hα (N + 1) c h
    have hred : ∀ s : ℝ,
        ∑ k : Fin (N + 1), c k.castSucc * iteratedDeriv k.1 (twoParamPsi κ₀ α) s = 0 := by
      intro s
      have hs := h s
      rw [Fin.sum_univ_castSucc] at hs
      simpa [hlast] using hs
    have hinit := ih (fun k => c k.castSucc) hred
    intro k
    refine Fin.lastCases ?_ ?_ k
    · exact hlast
    · intro j
      exact hinit j

/-- Constant modulus identity: `‖twoParamPsi κ₀ α s‖ = |κ₀|` for all `s : ℝ`. -/
theorem twoParamPsi_norm (κ₀ α s : ℝ) : ‖twoParamPsi κ₀ α s‖ = |κ₀| := by
  unfold twoParamPsi
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hexp : ‖Complex.exp (2 * Complex.I * (α : ℂ) * (Real.sin s : ℂ))‖ = 1 := by
    have harg : 2 * Complex.I * (α : ℂ) * (Real.sin s : ℂ) =
        ((2 * α * Real.sin s : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, mul_one]

/-- **Theorem 3 (`twoParam_psi_no_const_coeff_linear_ode`)**:
For any `κ₀ ≠ 0` and `α ≠ 0`, `twoParamPsi κ₀ α` has constant modulus `|κ₀|` and satisfies
no nontrivial constant-coefficient linear ODE of any order `N`. In particular, because
`|ψ|² ≡ κ₀²` is constant, this rules out genus `g = 0` plane waves and genus `g = 1`
stationary cubic NLS equations (`twoParam_psi_not_genus0`, `twoParam_psi_not_genus1_NLS`).
(Note: higher stationary AKNS/NLS flows of genus `g ≥ 2` contain nonlinear derivative terms
such as `|ψ_s|² ψ = κ₀² τ(s)² ψ` with non-constant `τ(s) = 2 α cos s`, so they do not reduce
to constant-coefficient linear ODEs.) -/
theorem twoParam_psi_no_const_coeff_linear_ode (κ₀ α : ℝ) (hκ : κ₀ ≠ 0) (hα : α ≠ 0) :
    (∀ s : ℝ, ‖twoParamPsi κ₀ α s‖ = |κ₀|) ∧
    (∀ (N : ℕ) (c : Fin (N + 1) → ℂ),
      c ⟨N, Nat.lt_succ_self N⟩ ≠ 0 →
      ¬ ∀ s : ℝ, ∑ k : Fin (N + 1), c k * iteratedDeriv k.1 (twoParamPsi κ₀ α) s = 0) := by
  refine ⟨fun s => twoParamPsi_norm κ₀ α s, ?_⟩
  intro N c hc hode
  have hall := twoParam_psi_linearIndependent_derivs κ₀ α hκ hα N c hode
  exact hc (hall ⟨N, Nat.lt_succ_self N⟩)

/-- Explicit genus `g = 0` obstruction: `twoParamPsi κ₀ α` is not a plane wave (`ψ' = c ψ`). -/
theorem twoParam_psi_not_genus0 (κ₀ α : ℝ) (hκ : κ₀ ≠ 0) (hα : α ≠ 0) :
    ¬ ∃ c : ℂ, ∀ s : ℝ, deriv (twoParamPsi κ₀ α) s = c * twoParamPsi κ₀ α s := by
  rintro ⟨c, hc⟩
  let coeffs : Fin 2 → ℂ := ![(-c), 1]
  have hode : ∀ s : ℝ,
      ∑ k : Fin 2, coeffs k * iteratedDeriv k.1 (twoParamPsi κ₀ α) s = 0 := by
    intro s
    simp only [Fin.sum_univ_two, coeffs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Fin.val_zero, Fin.val_one, iteratedDeriv_zero, iteratedDeriv_one]
    rw [hc s]
    ring
  have hzero := twoParam_psi_linearIndependent_derivs κ₀ α hκ hα 1 coeffs hode 1
  simp [coeffs] at hzero

/-- Explicit genus `g = 1` stationary NLS obstruction:
`ψ'' + c₁ ψ' + c₂ ψ + c₃ |ψ|² ψ ≠ 0` for all `c₁, c₂, c₃ : ℂ`. -/
theorem twoParam_psi_not_genus1_NLS (κ₀ α : ℝ) (hκ : κ₀ ≠ 0) (hα : α ≠ 0) :
    ¬ ∃ c₁ c₂ c₃ : ℂ, ∀ s : ℝ,
      iteratedDeriv 2 (twoParamPsi κ₀ α) s +
      c₁ * deriv (twoParamPsi κ₀ α) s +
      c₂ * twoParamPsi κ₀ α s +
      c₃ * ((‖twoParamPsi κ₀ α s‖ ^ 2 : ℝ) : ℂ) * twoParamPsi κ₀ α s = 0 := by
  rintro ⟨c₁, c₂, c₃, hc⟩
  let coeffs : Fin 3 → ℂ := ![c₂ + c₃ * ((κ₀ ^ 2 : ℝ) : ℂ), c₁, 1]
  have hode : ∀ s : ℝ,
      ∑ k : Fin 3, coeffs k * iteratedDeriv k.1 (twoParamPsi κ₀ α) s = 0 := by
    intro s
    simp only [Fin.sum_univ_three, coeffs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Fin.val_zero, Fin.val_one, Fin.val_two, iteratedDeriv_zero, iteratedDeriv_one]
    have hnorm : ‖twoParamPsi κ₀ α s‖ ^ 2 = κ₀ ^ 2 := by
      rw [twoParamPsi_norm, sq_abs]
    have hs := hc s
    rw [hnorm] at hs
    linear_combination hs
  have hzero := twoParam_psi_linearIndependent_derivs κ₀ α hκ hα 2 coeffs hode 2
  simp [coeffs] at hzero

end DG26.ProofCategoryBFiniteGapObstruction
