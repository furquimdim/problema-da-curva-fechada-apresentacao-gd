import TheoremStatements
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Proof of Theorem 4 Axis Evaluation (`α = 0`) and `holoChenPair` Norm Bounds & Summability (DG-26)

Proves:
1. `holoChen_norm_bound`: uniform factorial norm bounds for `holoChenI` and `holoChenJ`
   on `[0, 2π]` for continuous potentials bounded by `M ≥ 0`.
2. `holoChen_summable`: absolute summability of `holoChenI` and `holoChenJ` on `[0, 2π]`.
3. `theorem4_axis_alpha_zero`: exact evaluation `floquetTrace κ₀ 0 = 2 * Complex.cos (π * κ₀)`
   for all `κ₀ : ℂ`.

Directly targets the immutable `TheoremStatements.lean` (`Statements/`) with zero `sorry`, zero `admit`,
zero custom `axiom`, zero `grind`, and zero `native_decide`.
-/

namespace DG26.ProofT4Axis

open DG26.TheoremStatements
open MeasureTheory

private lemma holoChen_step_bound {f g : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hfb : ∀ t ∈ Set.Icc 0 (2 * Real.pi), ‖f t‖ ≤ M)
    {k : ℕ}
    (hgb : ∀ t ∈ Set.Icc 0 (2 * Real.pi), ‖g t‖ ≤ (M * t / 2) ^ k / (Nat.factorial k : ℝ))
    {s : ℝ} (hs : s ∈ Set.Icc 0 (2 * Real.pi)) :
    (1 / 2 : ℝ) * ‖∫ t in (0 : ℝ)..s, f t * g t‖ ≤
      (M * s / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
  have hbound : ∀ t ∈ Set.Ioc 0 s,
      ‖f t * g t‖ ≤ M * ((M * t / 2) ^ k / (Nat.factorial k : ℝ)) := by
    intro t ht
    have htIcc : t ∈ Set.Icc 0 (2 * Real.pi) := ⟨le_of_lt ht.1, le_trans ht.2 hs.2⟩
    rw [norm_mul]
    gcongr
    · exact hfb t htIcc
    · exact hgb t htIcc
  have hint_rhs : IntervalIntegrable
      (fun t => M * ((M * t / 2) ^ k / (Nat.factorial k : ℝ))) volume 0 s := by
    have hcont : Continuous (fun t : ℝ => M * ((M * t / 2) ^ k / (Nat.factorial k : ℝ))) := by
      fun_prop
    exact hcont.intervalIntegrable 0 s
  have hint_le : ‖∫ t in (0 : ℝ)..s, f t * g t‖ ≤
      ∫ t in (0 : ℝ)..s, M * ((M * t / 2) ^ k / (Nat.factorial k : ℝ)) :=
    intervalIntegral.norm_integral_le_of_norm_le hs.1
      (Filter.Eventually.of_forall hbound) hint_rhs
  have heval : ∫ t in (0 : ℝ)..s, M * ((M * t / 2) ^ k / (Nat.factorial k : ℝ)) =
      2 * ((M * s / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) := by
    have hrew : (fun t : ℝ => M * ((M * t / 2) ^ k / (Nat.factorial k : ℝ))) =
        fun t : ℝ => (M * (M / 2) ^ k / (Nat.factorial k : ℝ)) * t ^ k := by
      ext t
      have h1 : M * t / 2 = (M / 2) * t := by ring
      rw [h1, mul_pow]
      ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_pow]
    have h0 : (0 : ℝ) ^ (k + 1) = 0 := zero_pow (Nat.succ_ne_zero k)
    rw [h0, sub_zero]
    have hfac : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [hfac]
    have hpow : (M * s / 2) ^ (k + 1) = (M / 2) ^ (k + 1) * s ^ (k + 1) := by
      have h1 : M * s / 2 = (M / 2) * s := by ring
      rw [h1, mul_pow]
    rw [hpow, pow_succ]
    field_simp [hfac_ne, hk1_ne]
    ring
  calc (1 / 2 : ℝ) * ‖∫ t in (0 : ℝ)..s, f t * g t‖
      ≤ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..s, M * ((M * t / 2) ^ k / (Nat.factorial k : ℝ)) := by gcongr
    _ = (1 / 2 : ℝ) * (2 * ((M * s / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))) := by rw [heval]
    _ = (M * s / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by ring

/-- Uniform factorial norm bounds for `holoChenI` and `holoChenJ` on `[0, 2π]`. -/
theorem holoChen_norm_bound (ψPlus ψMinus : ℝ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hPb : ∀ t ∈ Set.Icc 0 (2 * Real.pi), ‖ψPlus t‖ ≤ M)
    (hMb : ∀ t ∈ Set.Icc 0 (2 * Real.pi), ‖ψMinus t‖ ≤ M)
    (m : ℕ) (s : ℝ) (hs : s ∈ Set.Icc 0 (2 * Real.pi)) :
    ‖holoChenI ψPlus ψMinus m s‖ ≤ (M * s / 2) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) ∧
    ‖holoChenJ ψPlus ψMinus m s‖ ≤ (M * s / 2) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ) := by
  have hall : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 (2 * Real.pi),
      ‖holoChenI ψPlus ψMinus n t‖ ≤ (M * t / 2) ^ (2 * n) / (Nat.factorial (2 * n) : ℝ) ∧
      ‖holoChenJ ψPlus ψMinus n t‖ ≤ (M * t / 2) ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      constructor
      · simp [holoChenI, holoChenPair]
      · have hJ0 : holoChenJ ψPlus ψMinus 0 t =
            (1 / 2 : ℂ) * ∫ u in (0 : ℝ)..t, ψMinus u * (1 : ℂ) := by
          simp [holoChenJ, holoChenPair]
        rw [hJ0, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
        have h1b : ∀ u ∈ Set.Icc 0 (2 * Real.pi),
            ‖(1 : ℂ)‖ ≤ (M * u / 2) ^ 0 / (Nat.factorial 0 : ℝ) := by
          intro u _; simp
        simpa using holoChen_step_bound hM hMb h1b ht
    | succ n ih =>
      have hI_succ : ∀ t ∈ Set.Icc 0 (2 * Real.pi),
          ‖holoChenI ψPlus ψMinus (n + 1) t‖ ≤
            (M * t / 2) ^ (2 * (n + 1)) / (Nat.factorial (2 * (n + 1)) : ℝ) := by
        intro t ht
        have hIdef : holoChenI ψPlus ψMinus (n + 1) t =
            -(1 / 2 : ℂ) * ∫ u in (0 : ℝ)..t, ψPlus u * holoChenJ ψPlus ψMinus n u := rfl
        rw [hIdef, norm_mul, norm_neg, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
        have hstep := holoChen_step_bound hM hPb (fun u hu => (ih u hu).2) ht
        simpa [Nat.mul_add, Nat.add_assoc] using hstep
      intro t ht
      refine ⟨hI_succ t ht, ?_⟩
      have hJdef : holoChenJ ψPlus ψMinus (n + 1) t =
          (1 / 2 : ℂ) * ∫ u in (0 : ℝ)..t, ψMinus u * holoChenI ψPlus ψMinus (n + 1) u := rfl
      rw [hJdef, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      exact holoChen_step_bound hM hMb hI_succ ht
  exact hall m s hs

/-- Summability of `holoChenI` and `holoChenJ` on `[0, 2π]` as a direct corollary of
    `holoChen_norm_bound`. -/
theorem holoChen_summable (ψPlus ψMinus : ℝ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hPb : ∀ t ∈ Set.Icc 0 (2 * Real.pi), ‖ψPlus t‖ ≤ M)
    (hMb : ∀ t ∈ Set.Icc 0 (2 * Real.pi), ‖ψMinus t‖ ≤ M)
    (s : ℝ) (hs : s ∈ Set.Icc 0 (2 * Real.pi)) :
    Summable (fun m : ℕ => holoChenI ψPlus ψMinus m s) ∧
    Summable (fun m : ℕ => holoChenJ ψPlus ψMinus m s) := by
  have hexp : Summable (fun n : ℕ => (M * s / 2) ^ n / (Nat.factorial n : ℝ)) :=
    (NormedSpace.expSeries_div_hasSum_exp ℝ (M * s / 2)).summable
  have heven : Summable (fun m : ℕ => (M * s / 2) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) :=
    hexp.comp_injective (fun a b h => by omega)
  have hodd : Summable (fun m : ℕ => (M * s / 2) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) :=
    hexp.comp_injective (fun a b h => by omega)
  exact ⟨Summable.of_norm_bounded heven (fun m => (holoChen_norm_bound ψPlus ψMinus M hM hPb hMb m s hs).1),
    Summable.of_norm_bounded hodd (fun m => (holoChen_norm_bound ψPlus ψMinus M hM hPb hMb m s hs).2)⟩

private lemma intervalIntegral_ofReal_pow (n : ℕ) (s : ℝ) :
    ∫ t in (0 : ℝ)..s, (t : ℂ) ^ n = (s : ℂ) ^ (n + 1) / ((n : ℂ) + 1) := by
  have h1 : (fun t : ℝ => (t : ℂ) ^ n) = fun t : ℝ => ((t ^ n : ℝ) : ℂ) := by
    ext t; push_cast; rfl
  rw [h1, intervalIntegral.integral_ofReal, integral_pow]
  have h0 : (0 : ℝ) ^ (n + 1) = 0 := zero_pow (Nat.succ_ne_zero n)
  rw [h0, sub_zero]
  push_cast
  rfl

private lemma holoChen_const_closed_form (κ₀ : ℂ) :
    ∀ (m : ℕ) (s : ℝ),
      holoChenI (fun _ => κ₀) (fun _ => κ₀) m s =
        (-1 : ℂ) ^ m * (κ₀ * (s : ℂ) / 2) ^ (2 * m) / (Nat.factorial (2 * m) : ℂ) ∧
      holoChenJ (fun _ => κ₀) (fun _ => κ₀) m s =
        (-1 : ℂ) ^ m * (κ₀ * (s : ℂ) / 2) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℂ)
  | 0, s => by
    constructor
    · simp [holoChenI, holoChenPair]
    · simp [holoChenJ, holoChenPair, intervalIntegral.integral_const]
      ring
  | m + 1, s => by
    have hI_all : ∀ u : ℝ,
        holoChenI (fun _ => κ₀) (fun _ => κ₀) (m + 1) u =
          (-1 : ℂ) ^ (m + 1) * (κ₀ * (u : ℂ) / 2) ^ (2 * (m + 1)) /
            (Nat.factorial (2 * (m + 1)) : ℂ) := by
      intro u
      have hIdef : holoChenI (fun _ => κ₀) (fun _ => κ₀) (m + 1) u =
          -(1 / 2 : ℂ) * ∫ t in (0 : ℝ)..u, κ₀ * holoChenJ (fun _ => κ₀) (fun _ => κ₀) m t := rfl
      rw [hIdef]
      have hfun : (fun t : ℝ => κ₀ * holoChenJ (fun _ => κ₀) (fun _ => κ₀) m t) =
          fun t : ℝ =>
            (κ₀ * (-1 : ℂ) ^ m * (κ₀ / 2) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℂ)) *
              (t : ℂ) ^ (2 * m + 1) := by
        ext t
        rw [(holoChen_const_closed_form κ₀ m t).2]
        have hsplit : κ₀ * (t : ℂ) / 2 = (κ₀ / 2) * (t : ℂ) := by ring
        rw [hsplit, mul_pow]
        ring
      rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral_ofReal_pow]
      have hfac : (Nat.factorial (2 * (m + 1)) : ℂ) =
          (((2 * m + 1 : ℕ) : ℂ) + 1) * (Nat.factorial (2 * m + 1) : ℂ) := by
        have hnat : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [hnat, Nat.factorial_succ]
        push_cast
        ring
      have hfac_ne : (Nat.factorial (2 * m + 1) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero (2 * m + 1)
      have hdenom_ne : (((2 * m + 1 : ℕ) : ℂ) + 1) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero (2 * m + 1)
      rw [hfac]
      have hsplit : κ₀ * (u : ℂ) / 2 = (κ₀ / 2) * (u : ℂ) := by ring
      have h2m2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [hsplit, mul_pow, h2m2, pow_succ, pow_succ (-1 : ℂ), pow_succ (κ₀ / 2)]
      field_simp [hfac_ne, hdenom_ne]
      ring
    refine ⟨hI_all s, ?_⟩
    have hJdef : holoChenJ (fun _ => κ₀) (fun _ => κ₀) (m + 1) s =
        (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, κ₀ * holoChenI (fun _ => κ₀) (fun _ => κ₀) (m + 1) t := rfl
    rw [hJdef]
    have hfun : (fun t : ℝ => κ₀ * holoChenI (fun _ => κ₀) (fun _ => κ₀) (m + 1) t) =
        fun t : ℝ =>
          (κ₀ * (-1 : ℂ) ^ (m + 1) * (κ₀ / 2) ^ (2 * (m + 1)) /
              (Nat.factorial (2 * (m + 1)) : ℂ)) *
            (t : ℂ) ^ (2 * (m + 1)) := by
      ext t
      rw [hI_all t]
      have hsplit : κ₀ * (t : ℂ) / 2 = (κ₀ / 2) * (t : ℂ) := by ring
      rw [hsplit, mul_pow]
      ring
    rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral_ofReal_pow]
    have hfac : (Nat.factorial (2 * (m + 1) + 1) : ℂ) =
        (((2 * (m + 1) : ℕ) : ℂ) + 1) * (Nat.factorial (2 * (m + 1)) : ℂ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hfac_ne : (Nat.factorial (2 * (m + 1)) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (2 * (m + 1))
    have hdenom_ne : (((2 * (m + 1) : ℕ) : ℂ) + 1) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (2 * (m + 1))
    rw [hfac]
    have hsplit : κ₀ * (s : ℂ) / 2 = (κ₀ / 2) * (s : ℂ) := by ring
    rw [hsplit, mul_pow, pow_succ (κ₀ / 2)]
    field_simp [hfac_ne, hdenom_ne]
    ring

/-- Exact evaluation of the Floquet discriminant on the axis `α = 0`:
    `floquetTrace κ₀ 0 = 2 * Complex.cos (π * κ₀)` for all `κ₀ : ℂ`. -/
theorem theorem4_axis_alpha_zero (κ₀ : ℂ) :
    floquetTrace κ₀ 0 = 2 * Complex.cos ((Real.pi : ℂ) * κ₀) := by
  have hcurv : twoParamBishopCurvature κ₀ 0 = fun _ => κ₀ := by
    ext s
    simp [twoParamBishopCurvature]
  have hcurvNeg : twoParamBishopCurvature κ₀ (-0) = fun _ => κ₀ := by
    simpa using hcurv
  have htrace : floquetTrace κ₀ 0 =
      2 * ∑' m : ℕ, holoChenI (fun _ => κ₀) (fun _ => κ₀) m (2 * Real.pi) := by
    simp [floquetTrace, twoParamMonodromy, Matrix.trace, hcurv, hcurvNeg, two_mul]
  rw [htrace]
  have hterm : (fun m : ℕ => holoChenI (fun _ => κ₀) (fun _ => κ₀) m (2 * Real.pi)) =
      fun m : ℕ =>
        (-1 : ℂ) ^ m * ((Real.pi : ℂ) * κ₀) ^ (2 * m) / (Nat.factorial (2 * m) : ℂ) := by
    ext m
    rw [(holoChen_const_closed_form κ₀ m (2 * Real.pi)).1]
    have harg : κ₀ * ((2 * Real.pi : ℝ) : ℂ) / 2 = (Real.pi : ℂ) * κ₀ := by
      push_cast
      ring
    rw [harg]
  rw [hterm, (Complex.hasSum_cos ((Real.pi : ℂ) * κ₀)).tsum_eq]


lemma holoChen_smul (ψPlus ψMinus : ℝ → ℂ) (c : ℂ) :
    ∀ (m : ℕ) (s : ℝ),
      holoChenI (fun t => c * ψPlus t) (fun t => c * ψMinus t) m s =
        c ^ (2 * m) * holoChenI ψPlus ψMinus m s ∧
      holoChenJ (fun t => c * ψPlus t) (fun t => c * ψMinus t) m s =
        c ^ (2 * m + 1) * holoChenJ ψPlus ψMinus m s
  | 0, s => by
    constructor
    · simp [holoChenI, holoChenPair]
    · simp only [holoChenJ, holoChenPair, intervalIntegral.integral_const_mul]
      ring
  | m + 1, s => by
    have hI_all : ∀ u : ℝ,
        holoChenI (fun t => c * ψPlus t) (fun t => c * ψMinus t) (m + 1) u =
          c ^ (2 * (m + 1)) * holoChenI ψPlus ψMinus (m + 1) u := by
      intro u
      have hIdef1 : holoChenI (fun t => c * ψPlus t) (fun t => c * ψMinus t) (m + 1) u =
          -(1 / 2 : ℂ) * ∫ t in (0 : ℝ)..u,
            (c * ψPlus t) * holoChenJ (fun t => c * ψPlus t) (fun t => c * ψMinus t) m t := rfl
      have hIdef2 : holoChenI ψPlus ψMinus (m + 1) u =
          -(1 / 2 : ℂ) * ∫ t in (0 : ℝ)..u, ψPlus t * holoChenJ ψPlus ψMinus m t := rfl
      rw [hIdef1, hIdef2]
      have hfun : (fun t : ℝ =>
          (c * ψPlus t) * holoChenJ (fun t => c * ψPlus t) (fun t => c * ψMinus t) m t) =
          fun t : ℝ => c ^ (2 * (m + 1)) * (ψPlus t * holoChenJ ψPlus ψMinus m t) := by
        ext t
        rw [(holoChen_smul ψPlus ψMinus c m t).2]
        have hpow : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [hpow, pow_succ]
        ring
      rw [hfun, intervalIntegral.integral_const_mul]
      ring
    refine ⟨hI_all s, ?_⟩
    have hJdef1 : holoChenJ (fun t => c * ψPlus t) (fun t => c * ψMinus t) (m + 1) s =
        (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s,
          (c * ψMinus t) * holoChenI (fun t => c * ψPlus t) (fun t => c * ψMinus t) (m + 1) t := rfl
    have hJdef2 : holoChenJ ψPlus ψMinus (m + 1) s =
        (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψMinus t * holoChenI ψPlus ψMinus (m + 1) t := rfl
    rw [hJdef1, hJdef2]
    have hfun : (fun t : ℝ =>
        (c * ψMinus t) * holoChenI (fun t => c * ψPlus t) (fun t => c * ψMinus t) (m + 1) t) =
        fun t : ℝ => c ^ (2 * (m + 1) + 1) * (ψMinus t * holoChenI ψPlus ψMinus (m + 1) t) := by
      ext t
      rw [hI_all t, pow_succ]
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
    ring

noncomputable def eCurv (α : ℂ) (s : ℝ) : ℂ :=
  twoParamBishopCurvature 1 α s

lemma twoParamBishopCurvature_eq_mul (κ₀ α : ℂ) :
    twoParamBishopCurvature κ₀ α = fun s => κ₀ * eCurv α s := by
  ext s
  simp [twoParamBishopCurvature, eCurv]

lemma continuous_eCurv (α : ℂ) : Continuous (eCurv α) := by
  unfold eCurv twoParamBishopCurvature
  fun_prop

lemma norm_eCurv_le (α : ℂ) (t : ℝ) :
    ‖eCurv α t‖ ≤ Real.exp (2 * ‖α‖) := by
  unfold eCurv twoParamBishopCurvature
  rw [one_mul, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  calc (2 * Complex.I * α * (Real.sin t : ℂ)).re
      ≤ ‖2 * Complex.I * α * (Real.sin t : ℂ)‖ := Complex.re_le_norm _
    _ = 2 * ‖α‖ * |Real.sin t| := by
        simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs, mul_one]
    _ ≤ 2 * ‖α‖ * 1 := by
        gcongr
        exact Real.abs_sin_le_one t
    _ = 2 * ‖α‖ := by ring

noncomputable def cI (α : ℂ) (m : ℕ) : ℂ :=
  holoChenI (eCurv α) (eCurv (-α)) m (2 * Real.pi)

noncomputable def traceCoeff (α : ℂ) (n : ℕ) : ℂ :=
  if n % 2 = 0 then cI α (n / 2) + cI (-α) (n / 2) else 0

lemma hasSum_floquetTrace (α κ₀ : ℂ) :
    HasSum (fun n : ℕ => traceCoeff α n * κ₀ ^ n) (floquetTrace κ₀ α) := by
  let M : ℝ := ‖κ₀‖ * Real.exp (2 * ‖α‖)
  have hM : 0 ≤ M := by positivity
  have hPb : ∀ t ∈ Set.Icc 0 (2 * Real.pi), ‖twoParamBishopCurvature κ₀ α t‖ ≤ M := by
    intro t _
    rw [twoParamBishopCurvature_eq_mul, norm_mul]
    dsimp only [M]
    have := norm_eCurv_le α t
    gcongr
  have hMb : ∀ t ∈ Set.Icc 0 (2 * Real.pi), ‖twoParamBishopCurvature κ₀ (-α) t‖ ≤ M := by
    intro t _
    rw [twoParamBishopCurvature_eq_mul, norm_mul]
    dsimp only [M]
    have h : ‖eCurv (-α) t‖ ≤ Real.exp (2 * ‖α‖) := by simpa [norm_neg] using norm_eCurv_le (-α) t
    gcongr
  have hs : (2 * Real.pi : ℝ) ∈ Set.Icc 0 (2 * Real.pi) :=
    ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hsum1 : Summable (fun m : ℕ =>
      holoChenI (twoParamBishopCurvature κ₀ α) (twoParamBishopCurvature κ₀ (-α)) m (2 * Real.pi)) :=
    (holoChen_summable _ _ M hM hPb hMb (2 * Real.pi) hs).1
  have hsum2 : Summable (fun m : ℕ =>
      holoChenI (twoParamBishopCurvature κ₀ (-α)) (twoParamBishopCurvature κ₀ α) m (2 * Real.pi)) :=
    (holoChen_summable _ _ M hM hMb hPb (2 * Real.pi) hs).1
  have htrace : floquetTrace κ₀ α =
      (∑' m : ℕ, holoChenI (twoParamBishopCurvature κ₀ α) (twoParamBishopCurvature κ₀ (-α)) m (2 * Real.pi)) +
      (∑' m : ℕ, holoChenI (twoParamBishopCurvature κ₀ (-α)) (twoParamBishopCurvature κ₀ α) m (2 * Real.pi)) := by
    simp [floquetTrace, twoParamMonodromy, Matrix.trace]
  have hadd : HasSum (fun m : ℕ =>
      holoChenI (twoParamBishopCurvature κ₀ α) (twoParamBishopCurvature κ₀ (-α)) m (2 * Real.pi) +
      holoChenI (twoParamBishopCurvature κ₀ (-α)) (twoParamBishopCurvature κ₀ α) m (2 * Real.pi))
      (floquetTrace κ₀ α) := by
    rw [htrace]
    exact hsum1.hasSum.add hsum2.hasSum
  have heven : HasSum (fun m : ℕ => (cI α m + cI (-α) m) * κ₀ ^ (2 * m)) (floquetTrace κ₀ α) := by
    refine hadd.congr_fun ?_
    intro m
    rw [twoParamBishopCurvature_eq_mul κ₀ α, twoParamBishopCurvature_eq_mul κ₀ (-α)]
    have h1 := (holoChen_smul (eCurv α) (eCurv (-α)) κ₀ m (2 * Real.pi)).1
    have h2 := (holoChen_smul (eCurv (-α)) (eCurv α) κ₀ m (2 * Real.pi)).1
    rw [h1, h2]
    have hcI1 : holoChenI (eCurv α) (eCurv (-α)) m (2 * Real.pi) = cI α m := rfl
    have hcI2 : holoChenI (eCurv (-α)) (eCurv α) m (2 * Real.pi) = cI (-α) m := by
      simp [cI]
    rw [hcI1, hcI2]
    ring
  have hinj : Function.Injective (fun m : ℕ => 2 * m) := by
    intro a b h
    dsimp at h
    omega
  have hzero : ∀ n ∉ Set.range (fun m : ℕ => 2 * m), traceCoeff α n * κ₀ ^ n = 0 := by
    intro n hn
    have hmod : n % 2 ≠ 0 := by
      intro h0
      exact hn ⟨n / 2, by dsimp; omega⟩
    simp [traceCoeff, hmod]
  refine (hinj.hasSum_iff hzero).mp ?_
  refine heven.congr_fun ?_
  intro m
  dsimp only [Function.comp_apply, traceCoeff]
  have hmod : (2 * m) % 2 = 0 := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  simp [hmod, hdiv]


end DG26.ProofT4Axis
