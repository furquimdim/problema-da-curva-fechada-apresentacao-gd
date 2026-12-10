import TheoremStatements
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Proof of Theorem 3 Conjunction 5: Chen Series Absolute Convergence and Tail Bound (DG-26)

Proves `theorem3_chen_convergence_and_tail` directly against the immutable
`TheoremStatements.lean` (`Statements/`) using pure `L¹` Fubini integration by parts and
exponential-series comparison.
-/

open MeasureTheory DG26.TheoremStatements

namespace DG26.ProofT3ChenBounds

/-- Cumulative half-curvature integral `K(s) = (1/2) ∫₀ˢ ‖ψ(t)‖ dt`. -/
noncomputable def chenCumul (ψ : ℝ → ℂ) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..s, ‖ψ t‖

lemma integrableOn_psi {L : ℝ} (B : BishopCurvatureData L) :
    IntegrableOn B.ψ (Set.Icc 0 L) volume := by
  have h1 : IntegrableOn (fun s => (B.k₁ s : ℂ)) (Set.Icc 0 L) volume :=
    Complex.ofRealCLM.integrable_comp B.hk₁_int
  have h2 : IntegrableOn (fun s => (B.k₂ s : ℂ)) (Set.Icc 0 L) volume :=
    Complex.ofRealCLM.integrable_comp B.hk₂_int
  have h2' : IntegrableOn (fun s => Complex.I * (B.k₂ s : ℂ)) (Set.Icc 0 L) volume :=
    h2.const_mul Complex.I
  exact h1.add h2'

lemma integrableOn_norm_psi {L : ℝ} (B : BishopCurvatureData L) :
    IntegrableOn (fun s => ‖B.ψ s‖) (Set.Icc 0 L) volume :=
  (integrableOn_psi B).norm

lemma continuousOn_chenCumul {L : ℝ} (B : BishopCurvatureData L) :
    ContinuousOn (chenCumul B.ψ) (Set.Icc 0 L) := by
  have hint : IntegrableOn (fun t => ‖B.ψ t‖) (Set.uIcc 0 L) volume := by
    rw [Set.uIcc_of_le (le_of_lt B.hL)]
    exact integrableOn_norm_psi B
  have hprim : ContinuousOn (fun s => ∫ t in (0 : ℝ)..s, ‖B.ψ t‖) (Set.uIcc 0 L) :=
    intervalIntegral.continuousOn_primitive_interval hint
  rw [Set.uIcc_of_le (le_of_lt B.hL)] at hprim
  exact continuousOn_const.mul hprim

lemma chenCumul_nonneg {L : ℝ} (B : BishopCurvatureData L) {s : ℝ}
    (hs : s ∈ Set.Icc 0 L) : 0 ≤ chenCumul B.ψ s := by
  unfold chenCumul
  apply mul_nonneg (by norm_num)
  exact intervalIntegral.integral_nonneg hs.1 (fun t _ => norm_nonneg _)

lemma chenCumul_le_param {L : ℝ} (B : BishopCurvatureData L) {s : ℝ}
    (hs : s ∈ Set.Icc 0 L) : chenCumul B.ψ s ≤ chenNormParam B.ψ L := by
  unfold chenCumul chenNormParam
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h1 : IntervalIntegrable (fun t => ‖B.ψ t‖) volume 0 s :=
    ((integrableOn_norm_psi B).mono_set (Set.uIcc_subset_Icc ⟨le_refl 0, le_of_lt B.hL⟩ hs)).intervalIntegrable
  have h2 : IntervalIntegrable (fun t => ‖B.ψ t‖) volume s L :=
    ((integrableOn_norm_psi B).mono_set (Set.uIcc_subset_Icc hs ⟨le_of_lt B.hL, le_refl L⟩)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hnonneg : 0 ≤ ∫ t in s..L, ‖B.ψ t‖ :=
    intervalIntegral.integral_nonneg hs.2 (fun t _ => norm_nonneg _)
  linarith

lemma chenNormParam_nonneg {L : ℝ} (B : BishopCurvatureData L) :
    0 ≤ chenNormParam B.ψ L := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_refl 0, le_of_lt B.hL⟩
  exact le_trans (chenCumul_nonneg B h0) (chenCumul_le_param B h0)

/-- Pure `L¹` integration by parts on `[0, s]` via Fubini's theorem:
    `∫₀ˢ f(t) (∫₀ᵗ h) dt + ∫₀ˢ (∫₀ᵗ f) h(t) dt = (∫₀ˢ f) (∫₀ˢ h)`. -/
lemma l1_integration_by_parts {𝕜 : Type*} [RCLike 𝕜] {s : ℝ} (hs : 0 ≤ s) {f h : ℝ → 𝕜}
    (hf : IntegrableOn f (Set.Ioc 0 s) volume)
    (hh : IntegrableOn h (Set.Ioc 0 s) volume) :
    (∫ t in (0 : ℝ)..s, f t * (∫ u in (0 : ℝ)..t, h u)) +
    (∫ t in (0 : ℝ)..s, (∫ u in (0 : ℝ)..t, f u) * h t) =
    (∫ t in (0 : ℝ)..s, f t) * (∫ u in (0 : ℝ)..s, h u) := by
  set μ := volume.restrict (Set.Ioc (0 : ℝ) s)
  have hfμ : Integrable f μ := hf
  have hhμ : Integrable h μ := hh
  have hprod : Integrable (fun p : ℝ × ℝ => f p.1 * h p.2) (μ.prod μ) :=
    hfμ.mul_prod hhμ
  set S₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  set S₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  have hS₁ : MeasurableSet S₁ := (isClosed_le continuous_snd continuous_fst).measurableSet
  have hS₂ : MeasurableSet S₂ := (isOpen_lt continuous_fst continuous_snd).measurableSet
  have h1_int : Integrable (S₁.indicator (fun p : ℝ × ℝ => f p.1 * h p.2)) (μ.prod μ) :=
    hprod.indicator hS₁
  have h2_int : Integrable (S₂.indicator (fun p : ℝ × ℝ => f p.1 * h p.2)) (μ.prod μ) :=
    hprod.indicator hS₂
  have hsplit : (fun p : ℝ × ℝ => f p.1 * h p.2) =
      fun p => S₁.indicator (fun q : ℝ × ℝ => f q.1 * h q.2) p +
               S₂.indicator (fun q : ℝ × ℝ => f q.1 * h q.2) p := by
    ext p
    by_cases hp : p.2 ≤ p.1
    · have hp2 : ¬ p.1 < p.2 := not_lt.mpr hp
      simp [S₁, S₂, hp, hp2]
    · have hp2 : p.1 < p.2 := lt_of_not_ge hp
      simp [S₁, S₂, hp, hp2]
  have hprod_eq : (∫ t in Set.Ioc (0 : ℝ) s, f t) * (∫ u in Set.Ioc (0 : ℝ) s, h u) =
      ∫ p, f p.1 * h p.2 ∂(μ.prod μ) := by
    rw [integral_prod_mul f h]
  have hsum_eq : ∫ p, f p.1 * h p.2 ∂(μ.prod μ) =
      (∫ p, S₁.indicator (fun q : ℝ × ℝ => f q.1 * h q.2) p ∂(μ.prod μ)) +
      (∫ p, S₂.indicator (fun q : ℝ × ℝ => f q.1 * h q.2) p ∂(μ.prod μ)) := by
    conv_lhs => rw [hsplit]
    exact integral_add h1_int h2_int
  have hI1 : ∫ p, S₁.indicator (fun q : ℝ × ℝ => f q.1 * h q.2) p ∂(μ.prod μ) =
      ∫ t in Set.Ioc (0 : ℝ) s, f t * (∫ u in Set.Ioc (0 : ℝ) t, h u) := by
    rw [integral_prod _ h1_int]
    refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    have hEq : (fun u => S₁.indicator (fun q : ℝ × ℝ => f q.1 * h q.2) (t, u)) =
        (Set.Iic t).indicator (fun u => f t * h u) := by
      ext u
      by_cases hu : u ≤ t <;> simp [S₁, hu]
    rw [hEq, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have hInter : Set.Iic t ∩ Set.Ioc (0 : ℝ) s = Set.Ioc (0 : ℝ) t := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      constructor
      · intro ⟨hut, hu0, _⟩; exact ⟨hu0, hut⟩
      · intro ⟨hu0, hut⟩; exact ⟨hut, hu0, le_trans hut ht.2⟩
    rw [hInter, integral_const_mul]
  have hI2 : ∫ p, S₂.indicator (fun q : ℝ × ℝ => f q.1 * h q.2) p ∂(μ.prod μ) =
      ∫ u in Set.Ioc (0 : ℝ) s, (∫ t in Set.Ioc (0 : ℝ) u, f t) * h u := by
    rw [integral_prod_symm _ h2_int]
    refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
    have hEq : (fun t => S₂.indicator (fun q : ℝ × ℝ => f q.1 * h q.2) (t, u)) =
        (Set.Iio u).indicator (fun t => f t * h u) := by
      ext t
      by_cases ht : t < u <;> simp [S₂, ht]
    rw [hEq, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hInter : Set.Iio u ∩ Set.Ioc (0 : ℝ) s = Set.Ioo (0 : ℝ) u := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
      constructor
      · intro ⟨htu, ht0, _⟩; exact ⟨ht0, htu⟩
      · intro ⟨ht0, htu⟩; exact ⟨htu, ht0, le_trans (le_of_lt htu) hu.2⟩
    rw [hInter, setIntegral_congr_set Ioo_ae_eq_Ioc, integral_mul_const]
  rw [intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hs,
      intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hs]
  have hcongr1 : ∫ t in Set.Ioc (0 : ℝ) s, f t * (∫ u in (0 : ℝ)..t, h u) =
      ∫ t in Set.Ioc (0 : ℝ) s, f t * (∫ u in Set.Ioc (0 : ℝ) t, h u) :=
    setIntegral_congr_fun measurableSet_Ioc (fun t ht => by
      rw [intervalIntegral.integral_of_le (le_of_lt ht.1)])
  have hcongr2 : ∫ t in Set.Ioc (0 : ℝ) s, (∫ u in (0 : ℝ)..t, f u) * h t =
      ∫ t in Set.Ioc (0 : ℝ) s, (∫ u in Set.Ioc (0 : ℝ) t, f u) * h t :=
    setIntegral_congr_fun measurableSet_Ioc (fun t ht => by
      rw [intervalIntegral.integral_of_le (le_of_lt ht.1)])
  rw [hcongr1, hcongr2, hprod_eq, hsum_eq, hI1, hI2]

/-- Exact simplex integral identity for any `L¹([0, L])` function `g`:
    `∫₀ˢ g(t) * (G(t)^n / n!) dt = G(s)^(n+1) / (n+1)!` where `G(s) = ∫₀ˢ g(t) dt`. -/
lemma integral_cumul_pow_div_factorial {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Icc 0 L) volume) :
    ∀ (n : ℕ) {s : ℝ}, s ∈ Set.Icc 0 L →
      (∫ t in (0 : ℝ)..s, g t * ((∫ u in (0 : ℝ)..t, g u) ^ n / (Nat.factorial n : ℝ))) =
        (∫ u in (0 : ℝ)..s, g u) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)
  | 0, s, _ => by simp
  | n + 1, s, hs => by
    have hG_cont : ContinuousOn (fun t => ∫ u in (0 : ℝ)..t, g u) (Set.Icc 0 L) := by
      have hint : IntegrableOn g (Set.uIcc 0 L) volume := by
        rw [Set.uIcc_of_le (le_of_lt hL)]; exact hg
      simpa [Set.uIcc_of_le (le_of_lt hL)] using intervalIntegral.continuousOn_primitive_interval hint
    have hh_int : IntegrableOn
        (fun t => g t * ((∫ u in (0 : ℝ)..t, g u) ^ n / (Nat.factorial n : ℝ)))
        (Set.Icc 0 L) volume :=
      hg.mul_continuousOn ((hG_cont.pow n).div_const _) isCompact_Icc
    have hsub : Set.Ioc (0 : ℝ) s ⊆ Set.Icc 0 L :=
      fun t ht => ⟨le_of_lt ht.1, le_trans ht.2 hs.2⟩
    have hibp := l1_integration_by_parts hs.1 (hg.mono_set hsub) (hh_int.mono_set hsub)
    have hH : ∀ t ∈ Set.Icc (0 : ℝ) s,
        (∫ u in (0 : ℝ)..t, g u * ((∫ x in (0 : ℝ)..u, g x) ^ n / (Nat.factorial n : ℝ))) =
          (∫ x in (0 : ℝ)..t, g x) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) :=
      fun t ht => integral_cumul_pow_div_factorial hL hg n ⟨ht.1, le_trans ht.2 hs.2⟩
    have hterm1 : (∫ t in (0 : ℝ)..s,
        g t * (∫ u in (0 : ℝ)..t, g u * ((∫ x in (0 : ℝ)..u, g x) ^ n / (Nat.factorial n : ℝ)))) =
        ∫ t in (0 : ℝ)..s, g t * ((∫ x in (0 : ℝ)..t, g x) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) := by
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [Set.uIcc_of_le hs.1] at ht
      rw [hH t ht]
    have hterm2 : (∫ t in (0 : ℝ)..s,
        (∫ u in (0 : ℝ)..t, g u) * (g t * ((∫ x in (0 : ℝ)..t, g x) ^ n / (Nat.factorial n : ℝ)))) =
        ((n + 1 : ℕ) : ℝ) * ∫ t in (0 : ℝ)..s,
          g t * ((∫ x in (0 : ℝ)..t, g x) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      have hfac : (Nat.factorial (n + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      rw [hfac, pow_succ]
      field_simp [hpos]
      ring
    have hrhs : (∫ t in (0 : ℝ)..s, g t) *
        (∫ u in (0 : ℝ)..s, g u * ((∫ x in (0 : ℝ)..u, g x) ^ n / (Nat.factorial n : ℝ))) =
        (∫ x in (0 : ℝ)..s, g x) ^ (n + 2) / (Nat.factorial (n + 1) : ℝ) := by
      rw [hH s ⟨hs.1, le_refl s⟩, pow_succ']; ring
    rw [hterm1, hterm2, hrhs] at hibp
    set I := ∫ t in (0 : ℝ)..s,
      g t * ((∫ x in (0 : ℝ)..t, g x) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
    have hcoeff : (1 + ((n + 1 : ℕ) : ℝ)) * I =
        (∫ x in (0 : ℝ)..s, g x) ^ (n + 2) / (Nat.factorial (n + 1) : ℝ) := by linarith
    have hfac2 : (Nat.factorial (n + 2) : ℝ) =
        (1 + ((n + 1 : ℕ) : ℝ)) * (Nat.factorial (n + 1) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hne : (1 + ((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    rw [hfac2]
    calc
      I = ((1 + ((n + 1 : ℕ) : ℝ)) * I) / (1 + ((n + 1 : ℕ) : ℝ)) := by field_simp [hne]
      _ = ((∫ x in (0 : ℝ)..s, g x) ^ (n + 2) / (Nat.factorial (n + 1) : ℝ)) /
            (1 + ((n + 1 : ℕ) : ℝ)) := by rw [hcoeff]
      _ = (∫ x in (0 : ℝ)..s, g x) ^ (n + 2) /
            ((1 + ((n + 1 : ℕ) : ℝ)) * (Nat.factorial (n + 1) : ℝ)) := by rw [div_div, mul_comm]

lemma integral_chenCumul_pow_div_factorial {L : ℝ} (B : BishopCurvatureData L)
    (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc 0 L) :
    (∫ t in (0 : ℝ)..s,
      ((1 / 2 : ℝ) * ‖B.ψ t‖) * (chenCumul B.ψ t ^ n / (Nat.factorial n : ℝ))) =
    chenCumul B.ψ s ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
  have hg : IntegrableOn (fun t => (1 / 2 : ℝ) * ‖B.ψ t‖) (Set.Icc 0 L) volume :=
    (integrableOn_norm_psi B).const_mul (1 / 2 : ℝ)
  have h := integral_cumul_pow_div_factorial B.hL hg n hs
  simpa only [chenCumul, intervalIntegral.integral_const_mul] using h

/-- Simultaneous induction proving continuity on `[0, L]` and factorial-weighted bounds for
    `chenI B.ψ m` and `chenJ B.ψ m`. -/
lemma chen_continuous_and_bound {L : ℝ} (B : BishopCurvatureData L) :
    ∀ m : ℕ,
      ContinuousOn (chenI B.ψ m) (Set.Icc 0 L) ∧
      (∀ s ∈ Set.Icc 0 L,
        ‖chenI B.ψ m s‖ ≤ chenCumul B.ψ s ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) ∧
      ContinuousOn (chenJ B.ψ m) (Set.Icc 0 L) ∧
      (∀ s ∈ Set.Icc 0 L,
        ‖chenJ B.ψ m s‖ ≤ chenCumul B.ψ s ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ))
  | 0 => by
    have hI0_eq : chenI B.ψ 0 = fun _ => (1 : ℂ) := rfl
    have hJ0_eq : chenJ B.ψ 0 = fun s => (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, B.ψ t := rfl
    have hψ_int : IntegrableOn B.ψ (Set.uIcc 0 L) volume := by
      rw [Set.uIcc_of_le (le_of_lt B.hL)]
      exact integrableOn_psi B
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hI0_eq]; exact continuousOn_const
    · intro s _
      rw [hI0_eq]; simp
    · rw [hJ0_eq]
      have hprim : ContinuousOn (fun s => ∫ t in (0 : ℝ)..s, B.ψ t) (Set.uIcc 0 L) :=
        intervalIntegral.continuousOn_primitive_interval hψ_int
      rw [Set.uIcc_of_le (le_of_lt B.hL)] at hprim
      exact continuousOn_const.mul hprim
    · intro s hs
      rw [hJ0_eq]
      simp only [norm_mul, one_div, norm_inv, Complex.norm_ofNat, mul_zero, zero_add,
        pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      have hle := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := B.ψ) hs.1
      unfold chenCumul
      rw [show (2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num]
      gcongr
  | m + 1 => by
    obtain ⟨_, _, hJm_cont, hJm_bound⟩ := chen_continuous_and_bound B m
    have hI_eq : chenI B.ψ (m + 1) = fun s =>
        -(1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, B.ψ t * starRingEnd ℂ (chenJ B.ψ m t) := rfl
    have hJ_eq : chenJ B.ψ (m + 1) = fun s =>
        (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, B.ψ t * starRingEnd ℂ (chenI B.ψ (m + 1) t) := rfl
    have hconjJ_cont : ContinuousOn (fun t => starRingEnd ℂ (chenJ B.ψ m t)) (Set.Icc 0 L) :=
      Complex.continuous_conj.comp_continuousOn hJm_cont
    have hfI_intOn : IntegrableOn (fun t => B.ψ t * starRingEnd ℂ (chenJ B.ψ m t))
        (Set.Icc 0 L) volume :=
      (integrableOn_psi B).mul_continuousOn hconjJ_cont isCompact_Icc
    have hI_cont : ContinuousOn (chenI B.ψ (m + 1)) (Set.Icc 0 L) := by
      rw [hI_eq]
      have hint : IntegrableOn (fun t => B.ψ t * starRingEnd ℂ (chenJ B.ψ m t))
          (Set.uIcc 0 L) volume := by
        rw [Set.uIcc_of_le (le_of_lt B.hL)]
        exact hfI_intOn
      have hprim := intervalIntegral.continuousOn_primitive_interval hint
      rw [Set.uIcc_of_le (le_of_lt B.hL)] at hprim
      exact continuousOn_const.mul hprim
    have hI_bound : ∀ s ∈ Set.Icc 0 L,
        ‖chenI B.ψ (m + 1) s‖ ≤
          chenCumul B.ψ s ^ (2 * (m + 1)) / (Nat.factorial (2 * (m + 1)) : ℝ) := by
      intro s hs
      rw [hI_eq]
      rw [norm_mul, show ‖-(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      have hstep1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hs.1
        (f := fun t => B.ψ t * starRingEnd ℂ (chenJ B.ψ m t))
      have hint_lhs : IntervalIntegrable
          (fun t => ((1 / 2 : ℝ) * ‖B.ψ t‖) * ‖chenJ B.ψ m t‖) volume 0 s := by
        have hOn : IntegrableOn (fun t => ((1 / 2 : ℝ) * ‖B.ψ t‖) * ‖chenJ B.ψ m t‖)
            (Set.Icc 0 L) volume :=
          IntegrableOn.mul_continuousOn
            ((integrableOn_norm_psi B).const_mul (1 / 2 : ℝ))
            hJm_cont.norm
            isCompact_Icc
        exact (hOn.mono_set (Set.uIcc_subset_Icc ⟨le_refl 0, le_of_lt B.hL⟩ hs)).intervalIntegrable
      have hint_rhs : IntervalIntegrable
          (fun t => ((1 / 2 : ℝ) * ‖B.ψ t‖) *
            (chenCumul B.ψ t ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ))) volume 0 s := by
        have hOn : IntegrableOn
            (fun t => ((1 / 2 : ℝ) * ‖B.ψ t‖) *
              (chenCumul B.ψ t ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)))
            (Set.Icc 0 L) volume :=
          IntegrableOn.mul_continuousOn ((integrableOn_norm_psi B).const_mul (1 / 2 : ℝ)) (((continuousOn_chenCumul B).pow (2 * m + 1)).div_const _) isCompact_Icc
        exact (hOn.mono_set (Set.uIcc_subset_Icc ⟨le_refl 0, le_of_lt B.hL⟩ hs)).intervalIntegrable
      calc
        (1 / 2 : ℝ) * ‖∫ t in (0 : ℝ)..s, B.ψ t * starRingEnd ℂ (chenJ B.ψ m t)‖
            ≤ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..s, ‖B.ψ t * starRingEnd ℂ (chenJ B.ψ m t)‖ := by gcongr
        _ = ∫ t in (0 : ℝ)..s, ((1 / 2 : ℝ) * ‖B.ψ t‖) * ‖chenJ B.ψ m t‖ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr (fun t _ => ?_)
          rw [norm_mul, Complex.norm_conj, mul_assoc]
        _ ≤ ∫ t in (0 : ℝ)..s,
              ((1 / 2 : ℝ) * ‖B.ψ t‖) *
                (chenCumul B.ψ t ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) := by
          refine intervalIntegral.integral_mono_on hs.1 hint_lhs hint_rhs (fun t ht => ?_)
          gcongr
          exact hJm_bound t ⟨ht.1, le_trans ht.2 hs.2⟩
        _ = chenCumul B.ψ s ^ (2 * m + 2) / (Nat.factorial (2 * m + 2) : ℝ) :=
          integral_chenCumul_pow_div_factorial B (2 * m + 1) hs
        _ = chenCumul B.ψ s ^ (2 * (m + 1)) / (Nat.factorial (2 * (m + 1)) : ℝ) := by
          ring_nf
    have hconjI_cont : ContinuousOn (fun t => starRingEnd ℂ (chenI B.ψ (m + 1) t)) (Set.Icc 0 L) :=
      Complex.continuous_conj.comp_continuousOn hI_cont
    have hfJ_intOn : IntegrableOn (fun t => B.ψ t * starRingEnd ℂ (chenI B.ψ (m + 1) t))
        (Set.Icc 0 L) volume :=
      (integrableOn_psi B).mul_continuousOn hconjI_cont isCompact_Icc
    have hJ_cont : ContinuousOn (chenJ B.ψ (m + 1)) (Set.Icc 0 L) := by
      rw [hJ_eq]
      have hint : IntegrableOn (fun t => B.ψ t * starRingEnd ℂ (chenI B.ψ (m + 1) t))
          (Set.uIcc 0 L) volume := by
        rw [Set.uIcc_of_le (le_of_lt B.hL)]
        exact hfJ_intOn
      have hprim := intervalIntegral.continuousOn_primitive_interval hint
      rw [Set.uIcc_of_le (le_of_lt B.hL)] at hprim
      exact continuousOn_const.mul hprim
    have hJ_bound : ∀ s ∈ Set.Icc 0 L,
        ‖chenJ B.ψ (m + 1) s‖ ≤
          chenCumul B.ψ s ^ (2 * (m + 1) + 1) / (Nat.factorial (2 * (m + 1) + 1) : ℝ) := by
      intro s hs
      rw [hJ_eq]
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      have hstep1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hs.1
        (f := fun t => B.ψ t * starRingEnd ℂ (chenI B.ψ (m + 1) t))
      have hint_lhs : IntervalIntegrable
          (fun t => ((1 / 2 : ℝ) * ‖B.ψ t‖) * ‖chenI B.ψ (m + 1) t‖) volume 0 s := by
        have hOn : IntegrableOn (fun t => ((1 / 2 : ℝ) * ‖B.ψ t‖) * ‖chenI B.ψ (m + 1) t‖)
            (Set.Icc 0 L) volume :=
          IntegrableOn.mul_continuousOn
            ((integrableOn_norm_psi B).const_mul (1 / 2 : ℝ))
            hI_cont.norm
            isCompact_Icc
        exact (hOn.mono_set (Set.uIcc_subset_Icc ⟨le_refl 0, le_of_lt B.hL⟩ hs)).intervalIntegrable
      have hint_rhs : IntervalIntegrable
          (fun t => ((1 / 2 : ℝ) * ‖B.ψ t‖) *
            (chenCumul B.ψ t ^ (2 * (m + 1)) / (Nat.factorial (2 * (m + 1)) : ℝ))) volume 0 s := by
        have hOn : IntegrableOn
            (fun t => ((1 / 2 : ℝ) * ‖B.ψ t‖) *
              (chenCumul B.ψ t ^ (2 * (m + 1)) / (Nat.factorial (2 * (m + 1)) : ℝ)))
            (Set.Icc 0 L) volume :=
          IntegrableOn.mul_continuousOn ((integrableOn_norm_psi B).const_mul (1 / 2 : ℝ)) (((continuousOn_chenCumul B).pow (2 * (m + 1))).div_const _) isCompact_Icc
        exact (hOn.mono_set (Set.uIcc_subset_Icc ⟨le_refl 0, le_of_lt B.hL⟩ hs)).intervalIntegrable
      calc
        (1 / 2 : ℝ) * ‖∫ t in (0 : ℝ)..s, B.ψ t * starRingEnd ℂ (chenI B.ψ (m + 1) t)‖
            ≤ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..s, ‖B.ψ t * starRingEnd ℂ (chenI B.ψ (m + 1) t)‖ := by gcongr
        _ = ∫ t in (0 : ℝ)..s, ((1 / 2 : ℝ) * ‖B.ψ t‖) * ‖chenI B.ψ (m + 1) t‖ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr (fun t _ => ?_)
          rw [norm_mul, Complex.norm_conj, mul_assoc]
        _ ≤ ∫ t in (0 : ℝ)..s,
              ((1 / 2 : ℝ) * ‖B.ψ t‖) *
                (chenCumul B.ψ t ^ (2 * (m + 1)) / (Nat.factorial (2 * (m + 1)) : ℝ)) := by
          refine intervalIntegral.integral_mono_on hs.1 hint_lhs hint_rhs (fun t ht => ?_)
          gcongr
          exact hI_bound t ⟨ht.1, le_trans ht.2 hs.2⟩
        _ = chenCumul B.ψ s ^ (2 * (m + 1) + 1) / (Nat.factorial (2 * (m + 1) + 1) : ℝ) :=
          integral_chenCumul_pow_div_factorial B (2 * (m + 1)) hs
    exact ⟨hI_cont, hI_bound, hJ_cont, hJ_bound⟩

private lemma chenI_norm_le_param {L : ℝ} (B : BishopCurvatureData L) (m : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc 0 L) :
    ‖chenI B.ψ m s‖ ≤ (chenNormParam B.ψ L) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) := by
  have h1 := (chen_continuous_and_bound B m).2.1 s hs
  have hK0 := chenCumul_nonneg B hs
  have hKL := chenCumul_le_param B hs
  grw [h1, hKL]

private lemma chenJ_norm_le_param {L : ℝ} (B : BishopCurvatureData L) (m : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc 0 L) :
    ‖chenJ B.ψ m s‖ ≤ (chenNormParam B.ψ L) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ) := by
  have h1 := (chen_continuous_and_bound B m).2.2.2 s hs
  have hK0 := chenCumul_nonneg B hs
  have hKL := chenCumul_le_param B hs
  grw [h1, hKL]

private lemma tail_term_le_geom {K : ℝ} (hK : 0 ≤ K) {N : ℕ} (hN : 2 * K ≤ (N : ℝ)) :
    ∀ j : ℕ,
      K ^ (N + 1 + j) / (Nat.factorial (N + 1 + j) : ℝ) ≤
        (K ^ (N + 1) / (Nat.factorial (N + 1) : ℝ)) * (1 / 2 : ℝ) ^ j
  | 0 => by simp
  | j + 1 => by
    have ih := tail_term_le_geom hK hN j
    have hidx : N + 1 + (j + 1) = (N + 1 + j) + 1 := by omega
    rw [hidx, pow_succ, Nat.factorial_succ]
    push_cast
    have hstep : K / ((N + 1 + j + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) := by
      have hpos : (0 : ℝ) < ((N + 1 + j + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ hpos (by norm_num)]
      have hle : (N : ℝ) ≤ ((N + 1 + j + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : N ≤ N + 1 + j + 1)
      linarith
    have hne1 : (Nat.factorial (N + 1 + j) : ℝ) ≠ 0 := by positivity
    have hne2 : ((N + 1 + j : ℝ) + 1) ≠ 0 := by positivity
    calc
      K ^ (N + 1 + j) * K / (((N + 1 + j : ℝ) + 1) * (Nat.factorial (N + 1 + j) : ℝ))
          = (K ^ (N + 1 + j) / (Nat.factorial (N + 1 + j) : ℝ)) *
              (K / ((N + 1 + j + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hne1, hne2]; left; ring
      _ ≤ (K ^ (N + 1) / (Nat.factorial (N + 1) : ℝ)) * (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) := by gcongr
      _ = (K ^ (N + 1) / (Nat.factorial (N + 1) : ℝ)) * (1 / 2 : ℝ) ^ (j + 1) := by
        rw [pow_succ]; ring

private lemma tail_sum_exp_le {K : ℝ} (hK : 0 ≤ K) {N : ℕ} (hN : 2 * K ≤ (N : ℝ)) :
    (∑' j : ℕ, K ^ (N + 1 + j) / (Nat.factorial (N + 1 + j) : ℝ)) ≤
      K ^ N / (Nat.factorial N : ℝ) := by
  have hsum_lhs : Summable (fun j : ℕ => K ^ (N + 1 + j) / (Nat.factorial (N + 1 + j) : ℝ)) :=
    (Real.summable_pow_div_factorial K).comp_injective (fun _ _ h => by omega)
  have hsum_rhs : Summable (fun j : ℕ =>
      (K ^ (N + 1) / (Nat.factorial (N + 1) : ℝ)) * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_two).mul_left _
  have h1 : (∑' j : ℕ, K ^ (N + 1 + j) / (Nat.factorial (N + 1 + j) : ℝ)) ≤
      ∑' j : ℕ, (K ^ (N + 1) / (Nat.factorial (N + 1) : ℝ)) * (1 / 2 : ℝ) ^ j :=
    hsum_lhs.tsum_le_tsum (tail_term_le_geom hK hN) hsum_rhs
  rw [tsum_mul_left, tsum_geometric_two] at h1
  have h2 : (K ^ (N + 1) / (Nat.factorial (N + 1) : ℝ)) * 2 ≤
      K ^ N / (Nat.factorial N : ℝ) := by
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    have hratio : 2 * K / ((N : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hne1 : (Nat.factorial N : ℝ) ≠ 0 := by positivity
    have hne2 : ((N : ℝ) + 1) ≠ 0 := by positivity
    calc
      K ^ N * K / (((N : ℝ) + 1) * (Nat.factorial N : ℝ)) * 2
          = (2 * K / ((N : ℝ) + 1)) * (K ^ N / (Nat.factorial N : ℝ)) := by
        field_simp [hne1, hne2]; ring
      _ ≤ 1 * (K ^ N / (Nat.factorial N : ℝ)) := by gcongr
      _ = K ^ N / (Nat.factorial N : ℝ) := one_mul _
  exact le_trans h1 h2

private lemma split_even_odd_tail {a : ℕ → ℝ} (ha : Summable a) (N : ℕ) :
    (∑' m : ℕ, a (2 * (m + (N / 2 + 1)))) + (∑' m : ℕ, a (2 * (m + (N + 1) / 2) + 1)) =
      ∑' j : ℕ, a (N + 1 + j) := by
  let b : ℕ → ℝ := fun j => a (N + 1 + j)
  have hb : Summable b := ha.comp_injective (fun _ _ h => by omega)
  have heven : Summable (fun m : ℕ => b (2 * m)) :=
    hb.comp_injective (fun _ _ h => by omega)
  have hodd : Summable (fun m : ℕ => b (2 * m + 1)) :=
    hb.comp_injective (fun _ _ h => by omega)
  have htsum : (∑' m : ℕ, b (2 * m)) + (∑' m : ℕ, b (2 * m + 1)) = ∑' j : ℕ, b j :=
    tsum_even_add_odd heven hodd
  rcases Nat.even_or_odd N with ⟨q, hq⟩ | ⟨q, hq⟩
  · have h1 : (fun m : ℕ => a (2 * (m + (N / 2 + 1)))) = fun m : ℕ => b (2 * m + 1) := by
      ext m; dsimp [b]; congr 1; omega
    have h2 : (fun m : ℕ => a (2 * (m + (N + 1) / 2) + 1)) = fun m : ℕ => b (2 * m) := by
      ext m; dsimp [b]; congr 1; omega
    rw [h1, h2, add_comm]
    exact htsum
  · have h1 : (fun m : ℕ => a (2 * (m + (N / 2 + 1)))) = fun m : ℕ => b (2 * m) := by
      ext m; dsimp [b]; congr 1; omega
    have h2 : (fun m : ℕ => a (2 * (m + (N + 1) / 2) + 1)) = fun m : ℕ => b (2 * m + 1) := by
      ext m; dsimp [b]; congr 1; omega
    rw [h1, h2]
    exact htsum

/-- **Theorem 3 (Conjunction 5):** Absolute convergence of the Chen iterated-integral series
    `∑' m, chenI B.ψ m s` and `∑' m, chenJ B.ψ m s` on `[0, L]` and the uniform tail bound
    `R_N ≤ K_L^N / N!` for all `N ≥ 2 K_L`. -/
theorem theorem3_chen_convergence_and_tail (L : ℝ) (B : BishopCurvatureData L) (s : ℝ)
    (hs : s ∈ Set.Icc 0 L) :
    Summable (fun m => ‖chenI B.ψ m s‖) ∧
    Summable (fun m => ‖chenJ B.ψ m s‖) ∧
    ∀ N : ℕ, 2 * chenNormParam B.ψ L ≤ (N : ℝ) →
      ‖(∑' m, chenI B.ψ m s) - ∑ m ∈ Finset.range (N / 2 + 1), chenI B.ψ m s‖ +
      ‖(∑' m, chenJ B.ψ m s) - ∑ m ∈ Finset.range ((N + 1) / 2), chenJ B.ψ m s‖ ≤
        (chenNormParam B.ψ L) ^ N / (Nat.factorial N : ℝ) := by
  set K := chenNormParam B.ψ L
  have hK_nonneg : 0 ≤ K := chenNormParam_nonneg B
  have hExp : Summable (fun k : ℕ => K ^ k / (Nat.factorial k : ℝ)) :=
    Real.summable_pow_div_factorial K
  have hExp_even : Summable (fun m : ℕ => K ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) :=
    hExp.comp_injective (fun _ _ h => by omega)
  have hExp_odd : Summable (fun m : ℕ => K ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) :=
    hExp.comp_injective (fun _ _ h => by omega)
  have hSumNormI : Summable (fun m => ‖chenI B.ψ m s‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => chenI_norm_le_param B m hs) hExp_even
  have hSumNormJ : Summable (fun m => ‖chenJ B.ψ m s‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => chenJ_norm_le_param B m hs) hExp_odd
  refine ⟨hSumNormI, hSumNormJ, ?_⟩
  intro N hN
  have hSumI : Summable (fun m => chenI B.ψ m s) := hSumNormI.of_norm
  have hSumJ : Summable (fun m => chenJ B.ψ m s) := hSumNormJ.of_norm
  have htailI_eq :
      (∑' m, chenI B.ψ m s) - ∑ m ∈ Finset.range (N / 2 + 1), chenI B.ψ m s =
        ∑' m, chenI B.ψ (m + (N / 2 + 1)) s := by
    rw [← hSumI.sum_add_tsum_nat_add (N / 2 + 1), add_sub_cancel_left]
  have htailJ_eq :
      (∑' m, chenJ B.ψ m s) - ∑ m ∈ Finset.range ((N + 1) / 2), chenJ B.ψ m s =
        ∑' m, chenJ B.ψ (m + (N + 1) / 2) s := by
    rw [← hSumJ.sum_add_tsum_nat_add ((N + 1) / 2), add_sub_cancel_left]
  rw [htailI_eq, htailJ_eq]
  have hSumNormI_shift : Summable (fun m => ‖chenI B.ψ (m + (N / 2 + 1)) s‖) :=
    hSumNormI.comp_injective (fun _ _ h => by omega)
  have hSumNormJ_shift : Summable (fun m => ‖chenJ B.ψ (m + (N + 1) / 2) s‖) :=
    hSumNormJ.comp_injective (fun _ _ h => by omega)
  have hExpI_shift : Summable (fun m : ℕ =>
      K ^ (2 * (m + (N / 2 + 1))) / (Nat.factorial (2 * (m + (N / 2 + 1))) : ℝ)) :=
    hExp_even.comp_injective (fun _ _ h => by omega)
  have hExpJ_shift : Summable (fun m : ℕ =>
      K ^ (2 * (m + (N + 1) / 2) + 1) / (Nat.factorial (2 * (m + (N + 1) / 2) + 1) : ℝ)) :=
    hExp_odd.comp_injective (fun _ _ h => by omega)
  have hI_le : ‖∑' m, chenI B.ψ (m + (N / 2 + 1)) s‖ ≤
      ∑' m : ℕ, K ^ (2 * (m + (N / 2 + 1))) / (Nat.factorial (2 * (m + (N / 2 + 1))) : ℝ) := by
    refine le_trans (norm_tsum_le_tsum_norm hSumNormI_shift) ?_
    exact hSumNormI_shift.tsum_le_tsum (fun m => chenI_norm_le_param B _ hs) hExpI_shift
  have hJ_le : ‖∑' m, chenJ B.ψ (m + (N + 1) / 2) s‖ ≤
      ∑' m : ℕ, K ^ (2 * (m + (N + 1) / 2) + 1) / (Nat.factorial (2 * (m + (N + 1) / 2) + 1) : ℝ) := by
    refine le_trans (norm_tsum_le_tsum_norm hSumNormJ_shift) ?_
    exact hSumNormJ_shift.tsum_le_tsum (fun m => chenJ_norm_le_param B _ hs) hExpJ_shift
  calc
    ‖∑' m, chenI B.ψ (m + (N / 2 + 1)) s‖ + ‖∑' m, chenJ B.ψ (m + (N + 1) / 2) s‖
        ≤ (∑' m : ℕ, K ^ (2 * (m + (N / 2 + 1))) / (Nat.factorial (2 * (m + (N / 2 + 1))) : ℝ)) +
          (∑' m : ℕ, K ^ (2 * (m + (N + 1) / 2) + 1) /
            (Nat.factorial (2 * (m + (N + 1) / 2) + 1) : ℝ)) := add_le_add hI_le hJ_le
    _ = ∑' j : ℕ, K ^ (N + 1 + j) / (Nat.factorial (N + 1 + j) : ℝ) :=
        split_even_odd_tail hExp N
    _ ≤ K ^ N / (Nat.factorial N : ℝ) :=
        tail_sum_exp_le hK_nonneg hN

end DG26.ProofT3ChenBounds
