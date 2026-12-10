import TheoremStatements
import Proof_T3_ChenBounds
import Proof_T3_SpinorODE
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Proof of Theorem 3 Conjunctions 1–4 and Full Theorem 3 Assembly (DG-26)

Proves directly against the immutable `TheoremStatements.lean` (`Statements/`):
- Conjunction 1: `SolvesClosedCurveProblem SpinorClosureConditions`
- Conjunction 2: `IsClosedBishopCurveInR3 L B ↔ BishopSpinorClosureConditions L B`
- Conjunction 3: `ContDiff ℝ (⊤ : ℕ∞) B.k₁ → ContDiff ℝ (⊤ : ℕ∞) B.k₂ → (IsSmoothClosedBishopCurveInR3 L B ↔ BishopSpinorClosureConditions L B)`
- Conjunction 4: `ClosureHierarchy_Statement`
and assembles `theorem3_spinor_characterization_full : Theorem3_SpinorCharacterization_Statement`
combining Conjunctions 1–4 with Conjunctions 5–8 from `Proof_T3_ChenBounds` and `Proof_T3_SpinorODE`.
-/

open MeasureTheory DG26.TheoremStatements DG26.ProofT3ChenBounds DG26.ProofT3SpinorODE

namespace DG26.ProofT3Equiv

-- ============================================================================
-- 1. Explicit SU(2) → SO(3) Double Cover & Algebraic Properties
-- ============================================================================

/-- Explicit double covering homomorphism `SU(2) → SO(3)` matching `spinorTangent` as column 0
    and `bishopHolonomyMatrix` at `b = 0, a² = exp(-i θ_B)`. -/
def spinorToSO3 (a b : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Complex.normSq a - Complex.normSq b, -2 * (a * b).re, -2 * (a * b).im;
     2 * (starRingEnd ℂ a * b).re, (starRingEnd ℂ a ^ 2 - b ^ 2).re, -(starRingEnd ℂ a ^ 2 + b ^ 2).im;
     2 * (starRingEnd ℂ a * b).im, (starRingEnd ℂ a ^ 2 - b ^ 2).im, (starRingEnd ℂ a ^ 2 + b ^ 2).re]

private lemma spinorToSO3_col0 (a b : ℂ) (i : Fin 3) :
    spinorToSO3 a b i 0 = spinorTangent a b i := by
  fin_cases i <;> rfl

private lemma spinorToSO3_one_zero : spinorToSO3 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinorToSO3]

lemma normSq_add_eq_one_of_isSU2 {a b : ℂ} (h : IsSU2 (su2Matrix a b)) :
    a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 = 1 := by
  have hdet := h.2
  simp only [su2Matrix, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hdet
  have hre := congr_arg Complex.re hdet
  simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.conj_re, Complex.conj_im,
    Complex.neg_im, Complex.one_re] at hre
  linarith

lemma isSO3_spinorToSO3 {a b : ℂ} (h : IsSU2 (su2Matrix a b)) :
    IsSO3 (spinorToSO3 a b) := by
  have h1 : a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 = 1 := normSq_add_eq_one_of_isSU2 h
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, spinorToSO3,
        Complex.normSq_apply, sq]
    · linear_combination (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 + 1) * h1
    · ring
    · ring
    · ring
    · linear_combination (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 + 1) * h1
    · ring
    · ring
    · ring
    · linear_combination (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 + 1) * h1
  · rw [Matrix.det_fin_three]
    simp [spinorToSO3, Complex.normSq_apply, sq]
    linear_combination
      ((a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) ^ 2 +
       (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) + 1) * h1

private lemma spinorTangent_eq_e1_iff {a b : ℂ} (h : IsSU2 (su2Matrix a b)) :
    (∀ i : Fin 3, spinorTangent a b i = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 0) ↔ b = 0 := by
  have h1 : a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 = 1 := normSq_add_eq_one_of_isSU2 h
  constructor
  · intro hT
    have h0 := hT 0
    simp only [spinorTangent, Matrix.cons_val_zero, Matrix.one_apply, ↓reduceIte,
      Complex.normSq_apply, sq] at h0
    apply Complex.ext
    · simp only [Complex.zero_re]; nlinarith
    · simp only [Complex.zero_im]; nlinarith
  · intro hb
    subst hb
    have ha : a.re ^ 2 + a.im ^ 2 = 1 := by simpa using h1
    intro i
    fin_cases i <;> simp [spinorTangent, Complex.normSq_apply, Matrix.one_apply]
    nlinarith

private lemma spinorToSO3_eq_bishopHolonomy_iff {a b : ℂ} (h : IsSU2 (su2Matrix a b)) (θ : ℝ) :
    spinorToSO3 a b = bishopHolonomyMatrix θ ↔
      b = 0 ∧ a ^ 2 = Complex.exp (-Complex.I * (θ : ℂ)) := by
  have h1 : a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 = 1 := normSq_add_eq_one_of_isSU2 h
  have hexp : Complex.exp (-Complex.I * (θ : ℂ)) =
      ↑(Real.cos θ) - ↑(Real.sin θ) * Complex.I := by
    have hneg : -Complex.I * (θ : ℂ) = ↑(-θ) * Complex.I := by push_cast; ring
    rw [hneg, Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    ring
  constructor
  · intro hM
    have h00 : spinorToSO3 a b 0 0 = bishopHolonomyMatrix θ 0 0 := congr_fun (congr_fun hM 0) 0
    simp [spinorToSO3, bishopHolonomyMatrix, Complex.normSq_apply] at h00
    have hb : b = 0 := by
      apply Complex.ext
      · simp only [Complex.zero_re]; nlinarith
      · simp only [Complex.zero_im]; nlinarith
    refine ⟨hb, ?_⟩
    subst hb
    have h11 : spinorToSO3 a 0 1 1 = bishopHolonomyMatrix θ 1 1 := congr_fun (congr_fun hM 1) 1
    have h21 : spinorToSO3 a 0 2 1 = bishopHolonomyMatrix θ 2 1 := congr_fun (congr_fun hM 2) 1
    simp [spinorToSO3, bishopHolonomyMatrix, sq] at h11 h21
    rw [hexp]
    apply Complex.ext
    · simp [sq, Complex.cos_ofReal_re, Complex.sin_ofReal_re]; linarith
    · simp [sq, Complex.cos_ofReal_re, Complex.sin_ofReal_re]; linarith
  · rintro ⟨hb, ha2⟩
    subst hb
    have ha : a.re ^ 2 + a.im ^ 2 = 1 := by simpa using h1
    rw [hexp] at ha2
    have hre := congr_arg Complex.re ha2
    have him := congr_arg Complex.im ha2
    simp [sq, Complex.cos_ofReal_re, Complex.sin_ofReal_re] at hre him
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spinorToSO3, bishopHolonomyMatrix, Complex.normSq_apply, sq] <;>
      nlinarith

-- ============================================================================
-- 2. Pure L¹ Integration by Parts, Product Rule & Iterated Gronwall Uniqueness
-- ============================================================================

private lemma intervalIntegrable_re {a b : ℝ} {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => (f t).re) volume a b :=
  ⟨Complex.reCLM.integrable_comp hf.1, Complex.reCLM.integrable_comp hf.2⟩

private lemma intervalIntegrable_im {a b : ℝ} {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => (f t).im) volume a b :=
  ⟨Complex.imCLM.integrable_comp hf.1, Complex.imCLM.integrable_comp hf.2⟩

private lemma l1_caratheodory_mul {L : ℝ} (hL : 0 < L)
    {u v fu fv : ℝ → ℂ} {u0 v0 : ℂ}
    (hfu : IntegrableOn fu (Set.Icc 0 L) volume)
    (hfv : IntegrableOn fv (Set.Icc 0 L) volume)
    (hu : ∀ s ∈ Set.Icc 0 L, u s = u0 + ∫ t in (0 : ℝ)..s, fu t)
    (hv : ∀ s ∈ Set.Icc 0 L, v s = v0 + ∫ t in (0 : ℝ)..s, fv t)
    {s : ℝ} (hs : s ∈ Set.Icc 0 L) :
    u s * v s = u0 * v0 + ∫ t in (0 : ℝ)..s, (fu t * v t + u t * fv t) := by
  have hsub : Set.Ioc (0 : ℝ) s ⊆ Set.Icc 0 L :=
    fun t ht => ⟨le_of_lt ht.1, le_trans ht.2 hs.2⟩
  have hibp := l1_integration_by_parts hs.1 (hfu.mono_set hsub) (hfv.mono_set hsub)
  have h0 : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_refl 0, le_of_lt hL⟩
  have hu_cont : ContinuousOn u (Set.Icc 0 L) := by
    have hint : IntegrableOn fu (Set.uIcc 0 L) volume := by
      rw [Set.uIcc_of_le (le_of_lt hL)]; exact hfu
    have hprim := intervalIntegral.continuousOn_primitive_interval hint
    rw [Set.uIcc_of_le (le_of_lt hL)] at hprim
    exact (continuousOn_const.add hprim).congr (fun t ht => hu t ht)
  have hv_cont : ContinuousOn v (Set.Icc 0 L) := by
    have hint : IntegrableOn fv (Set.uIcc 0 L) volume := by
      rw [Set.uIcc_of_le (le_of_lt hL)]; exact hfv
    have hprim := intervalIntegral.continuousOn_primitive_interval hint
    rw [Set.uIcc_of_le (le_of_lt hL)] at hprim
    exact (continuousOn_const.add hprim).congr (fun t ht => hv t ht)
  have h1 : IntervalIntegrable (fun t => fu t * v t) volume 0 s :=
    ((hfu.mul_continuousOn hv_cont isCompact_Icc).mono_set (Set.uIcc_subset_Icc h0 hs)).intervalIntegrable
  have h2 : IntervalIntegrable (fun t => u t * fv t) volume 0 s := by
    have hOn : IntegrableOn (fun t => fv t * u t) (Set.Icc 0 L) volume :=
      hfv.mul_continuousOn hu_cont isCompact_Icc
    have hOn' : IntegrableOn (fun t => u t * fv t) (Set.Icc 0 L) volume := by
      convert hOn using 1; ext t; ring
    exact (hOn'.mono_set (Set.uIcc_subset_Icc h0 hs)).intervalIntegrable
  have hfu_int : IntervalIntegrable fu volume 0 s :=
    (hfu.mono_set (Set.uIcc_subset_Icc h0 hs)).intervalIntegrable
  have hfv_int : IntervalIntegrable fv volume 0 s :=
    (hfv.mono_set (Set.uIcc_subset_Icc h0 hs)).intervalIntegrable
  have hfu_v_int : IntervalIntegrable (fun t => fu t * ∫ x in (0 : ℝ)..t, fv x) volume 0 s := by
    have hprim_cont : ContinuousOn (fun t => ∫ x in (0 : ℝ)..t, fv x) (Set.Icc 0 L) := by
      have hint : IntegrableOn fv (Set.uIcc 0 L) volume := by
        rw [Set.uIcc_of_le (le_of_lt hL)]; exact hfv
      simpa [Set.uIcc_of_le (le_of_lt hL)] using intervalIntegral.continuousOn_primitive_interval hint
    exact ((hfu.mul_continuousOn hprim_cont isCompact_Icc).mono_set (Set.uIcc_subset_Icc h0 hs)).intervalIntegrable
  have hfv_u_int : IntervalIntegrable (fun t => (∫ x in (0 : ℝ)..t, fu x) * fv t) volume 0 s := by
    have hprim_cont : ContinuousOn (fun t => ∫ x in (0 : ℝ)..t, fu x) (Set.Icc 0 L) := by
      have hint : IntegrableOn fu (Set.uIcc 0 L) volume := by
        rw [Set.uIcc_of_le (le_of_lt hL)]; exact hfu
      simpa [Set.uIcc_of_le (le_of_lt hL)] using intervalIntegral.continuousOn_primitive_interval hint
    have hOn : IntegrableOn (fun t => fv t * ∫ x in (0 : ℝ)..t, fu x) (Set.Icc 0 L) volume :=
      hfv.mul_continuousOn hprim_cont isCompact_Icc
    have hOn' : IntegrableOn (fun t => (∫ x in (0 : ℝ)..t, fu x) * fv t) (Set.Icc 0 L) volume := by
      convert hOn using 1; ext t; ring
    exact (hOn'.mono_set (Set.uIcc_subset_Icc h0 hs)).intervalIntegrable
  have hA : ∫ t in (0 : ℝ)..s, fu t * v t =
      (∫ t in (0 : ℝ)..s, fu t) * v0 + ∫ t in (0 : ℝ)..s, fu t * (∫ x in (0 : ℝ)..t, fv x) := by
    have hcongr : ∫ t in (0 : ℝ)..s, fu t * v t =
        ∫ t in (0 : ℝ)..s, (fu t * v0 + fu t * (∫ x in (0 : ℝ)..t, fv x)) := by
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [Set.uIcc_of_le hs.1] at ht
      rw [hv t ⟨ht.1, le_trans ht.2 hs.2⟩, mul_add]
    rw [hcongr, intervalIntegral.integral_add (hfu_int.mul_const v0) hfu_v_int,
      intervalIntegral.integral_mul_const]
  have hB : ∫ t in (0 : ℝ)..s, u t * fv t =
      u0 * (∫ t in (0 : ℝ)..s, fv t) + ∫ t in (0 : ℝ)..s, (∫ x in (0 : ℝ)..t, fu x) * fv t := by
    have hcongr : ∫ t in (0 : ℝ)..s, u t * fv t =
        ∫ t in (0 : ℝ)..s, (u0 * fv t + (∫ x in (0 : ℝ)..t, fu x) * fv t) := by
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [Set.uIcc_of_le hs.1] at ht
      rw [hu t ⟨ht.1, le_trans ht.2 hs.2⟩, add_mul]
    rw [hcongr, intervalIntegral.integral_add (hfv_int.const_mul u0) hfv_u_int,
      intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_add h1 h2, hA, hB, hu s hs, hv s hs]
  linear_combination -hibp

/-- Pure `L¹` Gronwall uniqueness via `n`-fold simplex iteration:
    if `0 ≤ d(s) ≤ ∫₀ˢ g(t) d(t) dt` on `[0, L]` with `g ≥ 0` integrable and `d` continuous,
    then `d ≡ 0` on `[0, L]`. -/
private lemma l1_gronwall_zero {L : ℝ} (hL : 0 < L) {g d : ℝ → ℝ}
    (hg_int : IntegrableOn g (Set.Icc 0 L) volume)
    (hg_nn : ∀ t ∈ Set.Icc 0 L, 0 ≤ g t)
    (hd_cont : ContinuousOn d (Set.Icc 0 L))
    (hd_nn : ∀ s ∈ Set.Icc 0 L, 0 ≤ d s)
    (hd_le : ∀ s ∈ Set.Icc 0 L, d s ≤ ∫ t in (0 : ℝ)..s, g t * d t) :
    ∀ s ∈ Set.Icc 0 L, d s = 0 := by
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hd_cont
  set M := max M0 0
  have hd_M : ∀ s ∈ Set.Icc 0 L, d s ≤ M := fun s hs =>
    le_trans (le_trans (le_abs_self _) (hM0 s hs)) (le_max_left _ _)
  have hG_cont : ContinuousOn (fun t => ∫ u in (0 : ℝ)..t, g u) (Set.Icc 0 L) := by
    have hint : IntegrableOn g (Set.uIcc 0 L) volume := by
      rw [Set.uIcc_of_le (le_of_lt hL)]; exact hg_int
    simpa [Set.uIcc_of_le (le_of_lt hL)] using intervalIntegral.continuousOn_primitive_interval hint
  have h0 : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_refl 0, le_of_lt hL⟩
  have hiter : ∀ n : ℕ, ∀ s ∈ Set.Icc 0 L,
      d s ≤ M * ((∫ u in (0 : ℝ)..s, g u) ^ n / (Nat.factorial n : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro s hs
      simpa using hd_M s hs
    | succ n ih =>
      intro s hs
      have hI1 : IntervalIntegrable (fun t => g t * d t) volume 0 s :=
        ((hg_int.mul_continuousOn hd_cont isCompact_Icc).mono_set (Set.uIcc_subset_Icc h0 hs)).intervalIntegrable
      have hI2 : IntervalIntegrable
          (fun t => M * (g t * ((∫ u in (0 : ℝ)..t, g u) ^ n / (Nat.factorial n : ℝ)))) volume 0 s := by
        have hOn : IntegrableOn
            (fun t => g t * ((∫ u in (0 : ℝ)..t, g u) ^ n / (Nat.factorial n : ℝ)))
            (Set.Icc 0 L) volume :=
          hg_int.mul_continuousOn ((hG_cont.pow n).div_const _) isCompact_Icc
        exact (IntegrableOn.mono_set (hOn.const_mul M) (Set.uIcc_subset_Icc h0 hs)).intervalIntegrable
      calc
        d s ≤ ∫ t in (0 : ℝ)..s, g t * d t := hd_le s hs
        _ ≤ ∫ t in (0 : ℝ)..s,
              M * (g t * ((∫ u in (0 : ℝ)..t, g u) ^ n / (Nat.factorial n : ℝ))) := by
          refine intervalIntegral.integral_mono_on hs.1 hI1 hI2 (fun t ht => ?_)
          have htL : t ∈ Set.Icc 0 L := ⟨ht.1, le_trans ht.2 hs.2⟩
          have hstep := mul_le_mul_of_nonneg_left (ih t htL) (hg_nn t htL)
          linarith
        _ = M * ∫ t in (0 : ℝ)..s,
              g t * ((∫ u in (0 : ℝ)..t, g u) ^ n / (Nat.factorial n : ℝ)) :=
          intervalIntegral.integral_const_mul M _
        _ = M * ((∫ u in (0 : ℝ)..s, g u) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) := by
          rw [integral_cumul_pow_div_factorial hL hg_int n hs]
  intro s hs
  have htend : Filter.Tendsto
      (fun n : ℕ => M * ((∫ u in (0 : ℝ)..s, g u) ^ n / (Nat.factorial n : ℝ)))
      Filter.atTop (nhds 0) := by
    have h0' := (Real.summable_pow_div_factorial (∫ u in (0 : ℝ)..s, g u)).tendsto_atTop_zero
    simpa using (tendsto_const_nhds (x := M)).mul h0'
  have hle0 : d s ≤ 0 :=
    ge_of_tendsto htend (Filter.Eventually.of_forall (fun n => hiter n s hs))
  exact le_antisymm hle0 (hd_nn s hs)

-- ============================================================================
-- 3. Spinor → Bishop Correspondence (Carathéodory L¹ and Classical C¹)
-- ============================================================================

private lemma isBishopCaratheodorySolution_of_spinor {L : ℝ} (B : BishopCurvatureData L)
    {a b : ℝ → ℂ} (hS : IsSpinorCaratheodorySolution L B.ψ a b) :
    IsBishopCaratheodorySolution B
      (fun s i => ∫ t in (0 : ℝ)..s, spinorToSO3 (a t) (b t) i 0)
      (fun s => spinorToSO3 (a s) (b s)) := by
  obtain ⟨ha0, hb0, ha_cont, hb_cont, hsu2, ha_int, hb_int⟩ := hS
  have hL := B.hL
  have h0 : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_refl 0, le_of_lt hL⟩
  have hψ_int := integrableOn_psi B
  set fa : ℝ → ℂ := fun t => -(1 / 2 : ℂ) * B.ψ t * starRingEnd ℂ (b t)
  set fb : ℝ → ℂ := fun t => (1 / 2 : ℂ) * B.ψ t * starRingEnd ℂ (a t)
  have hfa_int : IntegrableOn fa (Set.Icc 0 L) volume := by
    have h1 := hψ_int.mul_continuousOn (Complex.continuous_conj.comp_continuousOn hb_cont) isCompact_Icc
    simpa [fa, mul_assoc] using h1.const_mul (-(1 / 2 : ℂ))
  have hfb_int : IntegrableOn fb (Set.Icc 0 L) volume := by
    have h1 := hψ_int.mul_continuousOn (Complex.continuous_conj.comp_continuousOn ha_cont) isCompact_Icc
    simpa [fb, mul_assoc] using h1.const_mul (1 / 2 : ℂ)
  have hfa_conj_int : IntegrableOn (fun t => starRingEnd ℂ (fa t)) (Set.Icc 0 L) volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hfa_int
  have hfb_conj_int : IntegrableOn (fun t => starRingEnd ℂ (fb t)) (Set.Icc 0 L) volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hfb_int
  have ha_eq : ∀ s ∈ Set.Icc 0 L, a s = 1 + ∫ t in (0 : ℝ)..s, fa t := by
    intro s hs
    have h := ha_int s hs
    have hmul : ∫ t in (0 : ℝ)..s, fa t =
        -(1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, B.ψ t * starRingEnd ℂ (b t) := by
      simp only [fa, mul_assoc]
      exact intervalIntegral.integral_const_mul _ _
    rw [hmul, h]; ring
  have hb_eq : ∀ s ∈ Set.Icc 0 L, b s = 0 + ∫ t in (0 : ℝ)..s, fb t := by
    intro s hs
    have h := hb_int s hs
    have hmul : ∫ t in (0 : ℝ)..s, fb t =
        (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, B.ψ t * starRingEnd ℂ (a t) := by
      simp only [fb, mul_assoc]
      exact intervalIntegral.integral_const_mul _ _
    rw [hmul, h]; ring
  have ha_conj_eq : ∀ s ∈ Set.Icc 0 L,
      starRingEnd ℂ (a s) = 1 + ∫ t in (0 : ℝ)..s, starRingEnd ℂ (fa t) := by
    intro s hs
    have hcomm : ∫ t in (0 : ℝ)..s, starRingEnd ℂ (fa t) =
        starRingEnd ℂ (∫ t in (0 : ℝ)..s, fa t) :=
      Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
        ((hfa_int.mono_set (Set.uIcc_subset_Icc h0 hs)).intervalIntegrable)
    have h := congr_arg (starRingEnd ℂ) (ha_eq s hs)
    rw [map_add, map_one, ← hcomm] at h
    exact h
  have hb_conj_eq : ∀ s ∈ Set.Icc 0 L,
      starRingEnd ℂ (b s) = 0 + ∫ t in (0 : ℝ)..s, starRingEnd ℂ (fb t) := by
    intro s hs
    have hcomm : ∫ t in (0 : ℝ)..s, starRingEnd ℂ (fb t) =
        starRingEnd ℂ (∫ t in (0 : ℝ)..s, fb t) :=
      Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
        ((hfb_int.mono_set (Set.uIcc_subset_Icc h0 hs)).intervalIntegrable)
    have h := congr_arg (starRingEnd ℂ) (hb_eq s hs)
    rw [map_add, map_zero, ← hcomm] at h
    exact h
  have hF_cont : ContinuousOn (fun s => spinorToSO3 (a s) (b s)) (Set.Icc 0 L) := by
    refine continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (fun j => ?_))
    have ha_conj_cont : ContinuousOn (fun s => starRingEnd ℂ (a s)) (Set.Icc 0 L) :=
      Complex.continuous_conj.comp_continuousOn ha_cont
    match i, j with
    | 0, 0 =>
      exact (Complex.continuous_normSq.comp_continuousOn ha_cont).sub
        (Complex.continuous_normSq.comp_continuousOn hb_cont)
    | 0, 1 => exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (ha_cont.mul hb_cont))
    | 0, 2 => exact continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (ha_cont.mul hb_cont))
    | 1, 0 => exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (ha_conj_cont.mul hb_cont))
    | 1, 1 => exact Complex.continuous_re.comp_continuousOn ((ha_conj_cont.pow 2).sub (hb_cont.pow 2))
    | 1, 2 => exact (Complex.continuous_im.comp_continuousOn ((ha_conj_cont.pow 2).add (hb_cont.pow 2))).neg
    | 2, 0 => exact continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (ha_conj_cont.mul hb_cont))
    | 2, 1 => exact Complex.continuous_im.comp_continuousOn ((ha_conj_cont.pow 2).sub (hb_cont.pow 2))
    | 2, 2 => exact Complex.continuous_re.comp_continuousOn ((ha_conj_cont.pow 2).add (hb_cont.pow 2))
  refine ⟨?_, ?_, hF_cont, fun s hs => isSO3_spinorToSO3 (hsu2 s hs), ?_, fun _ _ _ => rfl⟩
  · dsimp only; rw [ha0, hb0]; exact spinorToSO3_one_zero
  · ext i; simp
  · intro s hs i j
    have ha_conj_cont : ContinuousOn (fun t => starRingEnd ℂ (a t)) (Set.Icc 0 L) :=
      Complex.continuous_conj.comp_continuousOn ha_cont
    have hb_conj_cont : ContinuousOn (fun t => starRingEnd ℂ (b t)) (Set.Icc 0 L) :=
      Complex.continuous_conj.comp_continuousOn hb_cont
    have hre_comm : ∀ {g : ℝ → ℂ}, IntervalIntegrable g volume 0 s →
        (∫ t in (0 : ℝ)..s, g t).re = ∫ t in (0 : ℝ)..s, (g t).re := fun hg =>
      (Complex.reCLM.intervalIntegral_comp_comm hg).symm
    have him_comm : ∀ {g : ℝ → ℂ}, IntervalIntegrable g volume 0 s →
        (∫ t in (0 : ℝ)..s, g t).im = ∫ t in (0 : ℝ)..s, (g t).im := fun hg =>
      (Complex.imCLM.intervalIntegral_comp_comm hg).symm
    have hint_prod : ∀ {f g : ℝ → ℂ}, IntegrableOn f (Set.Icc 0 L) volume →
        ContinuousOn g (Set.Icc 0 L) → IntervalIntegrable (fun t => f t * g t) volume 0 s :=
      fun hf hg => ((hf.mul_continuousOn hg isCompact_Icc).mono_set (Set.uIcc_subset_Icc h0 hs)).intervalIntegrable
    have hint_prod' : ∀ {f g : ℝ → ℂ}, ContinuousOn f (Set.Icc 0 L) →
        IntegrableOn g (Set.Icc 0 L) volume → IntervalIntegrable (fun t => f t * g t) volume 0 s := by
      intro f g hf hg
      have hOn : IntegrableOn (fun t => g t * f t) (Set.Icc 0 L) volume :=
        hg.mul_continuousOn hf isCompact_Icc
      have hOn' : IntegrableOn (fun t => f t * g t) (Set.Icc 0 L) volume := by
        convert hOn using 1; ext t; ring
      exact (hOn'.mono_set (Set.uIcc_subset_Icc h0 hs)).intervalIntegrable
    match i, j with
    | 0, 0 =>
      have h1 := l1_caratheodory_mul hL hfa_int hfa_conj_int ha_eq ha_conj_eq hs
      have h2 := l1_caratheodory_mul hL hfb_int hfb_conj_int hb_eq hb_conj_eq hs
      have hint1 := (hint_prod hfa_int ha_conj_cont).add (hint_prod' ha_cont hfa_conj_int)
      have hint2 := (hint_prod hfb_int hb_conj_cont).add (hint_prod' hb_cont hfb_conj_int)
      have hsub : (a s * starRingEnd ℂ (a s)).re - (b s * starRingEnd ℂ (b s)).re =
          1 + ∫ t in (0 : ℝ)..s,
            ((fa t * starRingEnd ℂ (a t) + a t * starRingEnd ℂ (fa t)).re -
             (fb t * starRingEnd ℂ (b t) + b t * starRingEnd ℂ (fb t)).re) := by
        rw [h1, h2, Complex.add_re, Complex.add_re, hre_comm hint1, hre_comm hint2,
          intervalIntegral.integral_sub (intervalIntegrable_re hint1) (intervalIntegrable_re hint2)]
        simp; ring
      have hnorm : ∀ z : ℂ, (z * starRingEnd ℂ z).re = Complex.normSq z := fun z => by
        simp [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      change Complex.normSq (a s) - Complex.normSq (b s) =
        1 + ∫ t in (0 : ℝ)..s, (spinorToSO3 (a t) (b t) * bishopMatrix (B.k₁ t) (B.k₂ t)) 0 0
      rw [← hnorm (a s), ← hnorm (b s), hsub]
      congr 1
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      simp [fa, fb, BishopCurvatureData.ψ, complexCurvature, Matrix.mul_apply,
        Fin.sum_univ_three, bishopMatrix, spinorToSO3]
      ring
    | 0, 1 =>
      have h1 := l1_caratheodory_mul hL hfa_int hfb_int ha_eq hb_eq hs
      have hint1 := (hint_prod hfa_int hb_cont).add (hint_prod' ha_cont hfb_int)
      have hre : -2 * (a s * b s).re =
          ∫ t in (0 : ℝ)..s, -2 * (fa t * b t + a t * fb t).re := by
        rw [h1, Complex.add_re, hre_comm hint1, intervalIntegral.integral_const_mul]
        simp
      change -2 * (a s * b s).re =
        0 + ∫ t in (0 : ℝ)..s, (spinorToSO3 (a t) (b t) * bishopMatrix (B.k₁ t) (B.k₂ t)) 0 1
      rw [hre, zero_add]
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      simp [fa, fb, BishopCurvatureData.ψ, complexCurvature, Matrix.mul_apply,
        Fin.sum_univ_three, bishopMatrix, spinorToSO3, Complex.normSq_apply]
      ring
    | 0, 2 =>
      have h1 := l1_caratheodory_mul hL hfa_int hfb_int ha_eq hb_eq hs
      have hint1 := (hint_prod hfa_int hb_cont).add (hint_prod' ha_cont hfb_int)
      have him : -2 * (a s * b s).im =
          ∫ t in (0 : ℝ)..s, -2 * (fa t * b t + a t * fb t).im := by
        rw [h1, Complex.add_im, him_comm hint1, intervalIntegral.integral_const_mul]
        simp
      change -2 * (a s * b s).im =
        0 + ∫ t in (0 : ℝ)..s, (spinorToSO3 (a t) (b t) * bishopMatrix (B.k₁ t) (B.k₂ t)) 0 2
      rw [him, zero_add]
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      simp [fa, fb, BishopCurvatureData.ψ, complexCurvature, Matrix.mul_apply,
        Fin.sum_univ_three, bishopMatrix, spinorToSO3, Complex.normSq_apply]
      ring
    | 1, 0 =>
      have h1 := l1_caratheodory_mul hL hfa_conj_int hfb_int ha_conj_eq hb_eq hs
      have hint1 := (hint_prod hfa_conj_int hb_cont).add (hint_prod' ha_conj_cont hfb_int)
      have hre : 2 * (starRingEnd ℂ (a s) * b s).re =
          ∫ t in (0 : ℝ)..s, 2 * (starRingEnd ℂ (fa t) * b t + starRingEnd ℂ (a t) * fb t).re := by
        rw [h1, Complex.add_re, hre_comm hint1, intervalIntegral.integral_const_mul]
        simp
      change 2 * (starRingEnd ℂ (a s) * b s).re =
        0 + ∫ t in (0 : ℝ)..s, (spinorToSO3 (a t) (b t) * bishopMatrix (B.k₁ t) (B.k₂ t)) 1 0
      rw [hre, zero_add]
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      simp [fa, fb, BishopCurvatureData.ψ, complexCurvature, Matrix.mul_apply,
        Fin.sum_univ_three, bishopMatrix, spinorToSO3, sq]
      ring
    | 1, 1 =>
      have h1 := l1_caratheodory_mul hL hfa_conj_int hfa_conj_int ha_conj_eq ha_conj_eq hs
      have h2 := l1_caratheodory_mul hL hfb_int hfb_int hb_eq hb_eq hs
      have hint1 := (hint_prod hfa_conj_int ha_conj_cont).add (hint_prod' ha_conj_cont hfa_conj_int)
      have hint2 := (hint_prod hfb_int hb_cont).add (hint_prod' hb_cont hfb_int)
      have hsub : (starRingEnd ℂ (a s) ^ 2 - b s ^ 2).re =
          1 + ∫ t in (0 : ℝ)..s,
            ((starRingEnd ℂ (fa t) * starRingEnd ℂ (a t) + starRingEnd ℂ (a t) * starRingEnd ℂ (fa t)).re -
             (fb t * b t + b t * fb t).re) := by
        rw [sq, sq, Complex.sub_re, h1, h2, Complex.add_re, Complex.add_re, hre_comm hint1,
          hre_comm hint2, intervalIntegral.integral_sub (intervalIntegrable_re hint1)
            (intervalIntegrable_re hint2)]
        simp; ring
      change (starRingEnd ℂ (a s) ^ 2 - b s ^ 2).re =
        1 + ∫ t in (0 : ℝ)..s, (spinorToSO3 (a t) (b t) * bishopMatrix (B.k₁ t) (B.k₂ t)) 1 1
      rw [hsub]
      congr 1
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      simp [fa, fb, BishopCurvatureData.ψ, complexCurvature, Matrix.mul_apply,
        Fin.sum_univ_three, bishopMatrix, spinorToSO3]
      ring
    | 1, 2 =>
      have h1 := l1_caratheodory_mul hL hfa_conj_int hfa_conj_int ha_conj_eq ha_conj_eq hs
      have h2 := l1_caratheodory_mul hL hfb_int hfb_int hb_eq hb_eq hs
      have hint1 := (hint_prod hfa_conj_int ha_conj_cont).add (hint_prod' ha_conj_cont hfa_conj_int)
      have hint2 := (hint_prod hfb_int hb_cont).add (hint_prod' hb_cont hfb_int)
      have hadd : -(starRingEnd ℂ (a s) ^ 2 + b s ^ 2).im =
          ∫ t in (0 : ℝ)..s,
            -((starRingEnd ℂ (fa t) * starRingEnd ℂ (a t) + starRingEnd ℂ (a t) * starRingEnd ℂ (fa t)).im +
              (fb t * b t + b t * fb t).im) := by
        rw [sq, sq, Complex.add_im, h1, h2, Complex.add_im, Complex.add_im, him_comm hint1,
          him_comm hint2, intervalIntegral.integral_neg,
          intervalIntegral.integral_add (intervalIntegrable_im hint1) (intervalIntegrable_im hint2)]
        simp
      change -(starRingEnd ℂ (a s) ^ 2 + b s ^ 2).im =
        0 + ∫ t in (0 : ℝ)..s, (spinorToSO3 (a t) (b t) * bishopMatrix (B.k₁ t) (B.k₂ t)) 1 2
      rw [hadd, zero_add]
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      simp [fa, fb, BishopCurvatureData.ψ, complexCurvature, Matrix.mul_apply,
        Fin.sum_univ_three, bishopMatrix, spinorToSO3]
      ring
    | 2, 0 =>
      have h1 := l1_caratheodory_mul hL hfa_conj_int hfb_int ha_conj_eq hb_eq hs
      have hint1 := (hint_prod hfa_conj_int hb_cont).add (hint_prod' ha_conj_cont hfb_int)
      have him : 2 * (starRingEnd ℂ (a s) * b s).im =
          ∫ t in (0 : ℝ)..s, 2 * (starRingEnd ℂ (fa t) * b t + starRingEnd ℂ (a t) * fb t).im := by
        rw [h1, Complex.add_im, him_comm hint1, intervalIntegral.integral_const_mul]
        simp
      change 2 * (starRingEnd ℂ (a s) * b s).im =
        0 + ∫ t in (0 : ℝ)..s, (spinorToSO3 (a t) (b t) * bishopMatrix (B.k₁ t) (B.k₂ t)) 2 0
      rw [him, zero_add]
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      simp [fa, fb, BishopCurvatureData.ψ, complexCurvature, Matrix.mul_apply,
        Fin.sum_univ_three, bishopMatrix, spinorToSO3, sq]
      ring
    | 2, 1 =>
      have h1 := l1_caratheodory_mul hL hfa_conj_int hfa_conj_int ha_conj_eq ha_conj_eq hs
      have h2 := l1_caratheodory_mul hL hfb_int hfb_int hb_eq hb_eq hs
      have hint1 := (hint_prod hfa_conj_int ha_conj_cont).add (hint_prod' ha_conj_cont hfa_conj_int)
      have hint2 := (hint_prod hfb_int hb_cont).add (hint_prod' hb_cont hfb_int)
      have hsub : (starRingEnd ℂ (a s) ^ 2 - b s ^ 2).im =
          ∫ t in (0 : ℝ)..s,
            ((starRingEnd ℂ (fa t) * starRingEnd ℂ (a t) + starRingEnd ℂ (a t) * starRingEnd ℂ (fa t)).im -
             (fb t * b t + b t * fb t).im) := by
        rw [sq, sq, Complex.sub_im, h1, h2, Complex.add_im, Complex.add_im, him_comm hint1,
          him_comm hint2, intervalIntegral.integral_sub (intervalIntegrable_im hint1)
            (intervalIntegrable_im hint2)]
        simp
      change (starRingEnd ℂ (a s) ^ 2 - b s ^ 2).im =
        0 + ∫ t in (0 : ℝ)..s, (spinorToSO3 (a t) (b t) * bishopMatrix (B.k₁ t) (B.k₂ t)) 2 1
      rw [hsub, zero_add]
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      simp [fa, fb, BishopCurvatureData.ψ, complexCurvature, Matrix.mul_apply,
        Fin.sum_univ_three, bishopMatrix, spinorToSO3]
      ring
    | 2, 2 =>
      have h1 := l1_caratheodory_mul hL hfa_conj_int hfa_conj_int ha_conj_eq ha_conj_eq hs
      have h2 := l1_caratheodory_mul hL hfb_int hfb_int hb_eq hb_eq hs
      have hint1 := (hint_prod hfa_conj_int ha_conj_cont).add (hint_prod' ha_conj_cont hfa_conj_int)
      have hint2 := (hint_prod hfb_int hb_cont).add (hint_prod' hb_cont hfb_int)
      have hadd : (starRingEnd ℂ (a s) ^ 2 + b s ^ 2).re =
          1 + ∫ t in (0 : ℝ)..s,
            ((starRingEnd ℂ (fa t) * starRingEnd ℂ (a t) + starRingEnd ℂ (a t) * starRingEnd ℂ (fa t)).re +
             (fb t * b t + b t * fb t).re) := by
        rw [sq, sq, Complex.add_re, h1, h2, Complex.add_re, Complex.add_re, hre_comm hint1,
          hre_comm hint2, intervalIntegral.integral_add (intervalIntegrable_re hint1)
            (intervalIntegrable_re hint2)]
        simp; ring
      change (starRingEnd ℂ (a s) ^ 2 + b s ^ 2).re =
        1 + ∫ t in (0 : ℝ)..s, (spinorToSO3 (a t) (b t) * bishopMatrix (B.k₁ t) (B.k₂ t)) 2 2
      rw [hadd]
      congr 1
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      simp [fa, fb, BishopCurvatureData.ψ, complexCurvature, Matrix.mul_apply,
        Fin.sum_univ_three, bishopMatrix, spinorToSO3]
      ring

private lemma integrableOn_bishopMatrix_entry {L : ℝ} (B : BishopCurvatureData L) (k j : Fin 3) :
    IntegrableOn (fun t => bishopMatrix (B.k₁ t) (B.k₂ t) k j) (Set.Icc 0 L) volume := by
  match k, j with
  | 0, 0 => exact integrableOn_const (hs := measure_Icc_lt_top.ne)
  | 0, 1 => exact B.hk₁_int.neg
  | 0, 2 => exact B.hk₂_int.neg
  | 1, 0 => exact B.hk₁_int
  | 1, 1 => exact integrableOn_const (hs := measure_Icc_lt_top.ne)
  | 1, 2 => exact integrableOn_const (hs := measure_Icc_lt_top.ne)
  | 2, 0 => exact B.hk₂_int
  | 2, 1 => exact integrableOn_const (hs := measure_Icc_lt_top.ne)
  | 2, 2 => exact integrableOn_const (hs := measure_Icc_lt_top.ne)

private lemma continuousOn_matrix_entry {L : ℝ} {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hF : ContinuousOn F (Set.Icc 0 L)) (i j : Fin 3) :
    ContinuousOn (fun s => F s i j) (Set.Icc 0 L) :=
  continuousOn_pi.mp (continuousOn_pi.mp hF i) j

private lemma intervalIntegrable_mul_bishopMatrix {L : ℝ} (B : BishopCurvatureData L)
    {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hM : ContinuousOn M (Set.Icc 0 L))
    {s : ℝ} (hs : s ∈ Set.Icc 0 L) (i j : Fin 3) :
    IntervalIntegrable (fun t => (M t * bishopMatrix (B.k₁ t) (B.k₂ t)) i j) volume 0 s := by
  simp_rw [Matrix.mul_apply]
  have h0 : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_refl 0, le_of_lt B.hL⟩
  have hterm : ∀ k : Fin 3, IntegrableOn
      (fun t => M t i k * bishopMatrix (B.k₁ t) (B.k₂ t) k j) (Set.Icc 0 L) volume := by
    intro k
    have hOn := (integrableOn_bishopMatrix_entry B k j).mul_continuousOn
      (continuousOn_matrix_entry hM i k) isCompact_Icc
    convert hOn using 1; ext t; ring
  exact (IntegrableOn.mono_set (integrable_finset_sum _ (fun k _ => hterm k)) (Set.uIcc_subset_Icc h0 hs)).intervalIntegrable

private lemma bishop_caratheodory_unique {L : ℝ} (B : BishopCurvatureData L)
    {γ₁ γ₂ : ℝ → Fin 3 → ℝ} {F₁ F₂ : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (h1 : IsBishopCaratheodorySolution B γ₁ F₁)
    (h2 : IsBishopCaratheodorySolution B γ₂ F₂) :
    (∀ s ∈ Set.Icc 0 L, F₁ s = F₂ s) ∧ (∀ s ∈ Set.Icc 0 L, γ₁ s = γ₂ s) := by
  obtain ⟨_, _, hF1_cont, _, hF1_int, hγ1_int⟩ := h1
  obtain ⟨_, _, hF2_cont, _, hF2_int, hγ2_int⟩ := h2
  have h0 : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_refl 0, le_of_lt B.hL⟩
  have hD_cont : ContinuousOn (fun t => F₁ t - F₂ t) (Set.Icc 0 L) := hF1_cont.sub hF2_cont
  set g : ℝ → ℝ := fun t => |B.k₁ t| + |B.k₂ t|
  set d : ℝ → ℝ := fun s => ∑ i : Fin 3, ∑ j : Fin 3, |F₁ s i j - F₂ s i j|
  have hg_int : IntegrableOn g (Set.Icc 0 L) volume := B.hk₁_int.norm.add B.hk₂_int.norm
  have hg_nn : ∀ t ∈ Set.Icc 0 L, 0 ≤ g t := fun t _ => by dsimp [g]; positivity
  have hd_cont : ContinuousOn d (Set.Icc 0 L) :=
    continuousOn_finset_sum _ (fun i _ => continuousOn_finset_sum _ (fun j _ =>
      ((continuousOn_matrix_entry hF1_cont i j).sub (continuousOn_matrix_entry hF2_cont i j)).abs))
  have hd_nn : ∀ s ∈ Set.Icc 0 L, 0 ≤ d s := fun s _ => by dsimp [d]; positivity
  have hd_le : ∀ s ∈ Set.Icc 0 L, d s ≤ ∫ t in (0 : ℝ)..s, g t * d t := by
    intro s hs
    have hD_int : ∀ (i j : Fin 3),
        IntervalIntegrable (fun t => ((F₁ t - F₂ t) * bishopMatrix (B.k₁ t) (B.k₂ t)) i j) volume 0 s :=
      fun i j => intervalIntegrable_mul_bishopMatrix B hD_cont hs i j
    have hentry : ∀ i j : Fin 3,
        |F₁ s i j - F₂ s i j| ≤
          ∫ t in (0 : ℝ)..s, |((F₁ t - F₂ t) * bishopMatrix (B.k₁ t) (B.k₂ t)) i j| := by
      intro i j
      have h1ij := intervalIntegrable_mul_bishopMatrix B hF1_cont hs i j
      have h2ij := intervalIntegrable_mul_bishopMatrix B hF2_cont hs i j
      have hdiff : F₁ s i j - F₂ s i j =
          ∫ t in (0 : ℝ)..s, ((F₁ t - F₂ t) * bishopMatrix (B.k₁ t) (B.k₂ t)) i j := by
        rw [hF1_int s hs i j, hF2_int s hs i j, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub h1ij h2ij]
        refine intervalIntegral.integral_congr (fun t _ => ?_)
        rw [sub_mul, Matrix.sub_apply]
      rw [hdiff]
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (μ := volume) hs.1
          (f := fun t => ((F₁ t - F₂ t) * bishopMatrix (B.k₁ t) (B.k₂ t)) i j)
    have hrow_int : ∀ i : Fin 3,
        IntervalIntegrable
          (fun t => ∑ j : Fin 3, |((F₁ t - F₂ t) * bishopMatrix (B.k₁ t) (B.k₂ t)) i j|) volume 0 s := by
      intro i
      have := IntervalIntegrable.sum (Finset.univ : Finset (Fin 3)) (fun j _ => (hD_int i j).abs)
      simpa [Finset.sum_apply] using this
    have hsum_le : d s ≤ ∫ t in (0 : ℝ)..s,
        ∑ i : Fin 3, ∑ j : Fin 3, |((F₁ t - F₂ t) * bishopMatrix (B.k₁ t) (B.k₂ t)) i j| := by
      have h1 : d s ≤ ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ t in (0 : ℝ)..s, |((F₁ t - F₂ t) * bishopMatrix (B.k₁ t) (B.k₂ t)) i j| := by
        dsimp [d]; gcongr with i _ j _; exact hentry i j
      have h2 : (∑ i : Fin 3, ∑ j : Fin 3,
          ∫ t in (0 : ℝ)..s, |((F₁ t - F₂ t) * bishopMatrix (B.k₁ t) (B.k₂ t)) i j|) =
          ∫ t in (0 : ℝ)..s,
            ∑ i : Fin 3, ∑ j : Fin 3, |((F₁ t - F₂ t) * bishopMatrix (B.k₁ t) (B.k₂ t)) i j| := by
        have hinner : ∀ i : Fin 3,
            (∑ j : Fin 3, ∫ t in (0 : ℝ)..s, |((F₁ t - F₂ t) * bishopMatrix (B.k₁ t) (B.k₂ t)) i j|) =
            ∫ t in (0 : ℝ)..s, ∑ j : Fin 3, |((F₁ t - F₂ t) * bishopMatrix (B.k₁ t) (B.k₂ t)) i j| :=
          fun i => (intervalIntegral.integral_finset_sum (fun j _ => (hD_int i j).abs)).symm
        simp_rw [hinner]
        exact (intervalIntegral.integral_finset_sum (fun i _ => hrow_int i)).symm
      linarith
    refine le_trans hsum_le (intervalIntegral.integral_mono_on hs.1 ?_ ?_ (fun t _ => ?_))
    · have := IntervalIntegrable.sum (Finset.univ : Finset (Fin 3)) (fun i _ => hrow_int i)
      simpa [Finset.sum_apply] using this
    · exact ((hg_int.mul_continuousOn hd_cont isCompact_Icc).mono_set (Set.uIcc_subset_Icc h0 hs)).intervalIntegrable
    · simp only [d, g, Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      simp [Fin.sum_univ_three, Matrix.mul_apply, bishopMatrix, abs_mul]
      have htri := abs_add_le ((F₁ t i 1 - F₂ t i 1) * B.k₁ t) ((F₁ t i 2 - F₂ t i 2) * B.k₂ t)
      rw [abs_mul, abs_mul] at htri
      nlinarith [abs_nonneg (F₁ t i 0 - F₂ t i 0), abs_nonneg (F₁ t i 1 - F₂ t i 1),
        abs_nonneg (F₁ t i 2 - F₂ t i 2), abs_nonneg (B.k₁ t), abs_nonneg (B.k₂ t)]
  have hd_zero := l1_gronwall_zero B.hL hg_int hg_nn hd_cont hd_nn hd_le
  have hF_eq : ∀ s ∈ Set.Icc 0 L, F₁ s = F₂ s := by
    intro s hs
    have hds := hd_zero s hs
    ext i j
    have hle : |F₁ s i j - F₂ s i j| ≤ d s := by
      have hi : ∑ j' : Fin 3, |F₁ s i j' - F₂ s i j'| ≤ d s :=
        Finset.single_le_sum (f := fun i' => ∑ j' : Fin 3, |F₁ s i' j' - F₂ s i' j'|)
          (fun i' _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ i)
      have hj : |F₁ s i j - F₂ s i j| ≤ ∑ j' : Fin 3, |F₁ s i j' - F₂ s i j'| :=
        Finset.single_le_sum (f := fun j' => |F₁ s i j' - F₂ s i j'|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      exact le_trans hj hi
    have habs : |F₁ s i j - F₂ s i j| = 0 := le_antisymm (by linarith) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp habs)
  refine ⟨hF_eq, fun s hs => ?_⟩
  ext i
  rw [hγ1_int s hs i, hγ2_int s hs i]
  refine intervalIntegral.integral_congr (fun t ht => ?_)
  rw [Set.uIcc_of_le hs.1] at ht
  rw [hF_eq t ⟨ht.1, le_trans ht.2 hs.2⟩]

-- ============================================================================
-- 4. Conjunction 4 (`ClosureHierarchy_Statement`) & Conjunction 2 (L¹ Bishop)
-- ============================================================================

private lemma theorem3_closure_hierarchy : ClosureHierarchy_Statement := by
  constructor
  · intro F L θ_B
    refine ⟨fun hF i => by rw [hF], fun hB i => ?_⟩
    rw [hB, Matrix.mul_apply, Fin.sum_univ_three]
    simp [bishopHolonomyMatrix]
  · intro L B γ F a b hB hS
    set F_s : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s => spinorToSO3 (a s) (b s)
    set γ_s : ℝ → Fin 3 → ℝ := fun s i => ∫ t in (0 : ℝ)..s, F_s t i 0
    have hBs : IsBishopCaratheodorySolution B γ_s F_s :=
      isBishopCaratheodorySolution_of_spinor B hS
    have ⟨hFeq, hγeq⟩ := bishop_caratheodory_unique B hB hBs
    have hLL : L ∈ Set.Icc 0 L := ⟨le_of_lt B.hL, le_refl L⟩
    have hF0 : F 0 = 1 := hB.1
    have hγ0 : γ 0 = 0 := hB.2.1
    have hFL : F L = spinorToSO3 (a L) (b L) := hFeq L hLL
    have hγL : γ L = γ_s L := hγeq L hLL
    have hsu2L : IsSU2 (su2Matrix (a L) (b L)) := hS.2.2.2.2.1 L hLL
    refine ⟨?_, ?_, ?_⟩
    · unfold TangentClosed
      simp only [hFL, hF0, spinorToSO3_col0]
      exact spinorTangent_eq_e1_iff hsu2L
    · unfold BishopFrameClosed
      simp only [hFL, hF0, one_mul]
      exact spinorToSO3_eq_bishopHolonomy_iff hsu2L B.θ_B
    · unfold PositionClosed
      rw [hγL, hγ0, funext_iff]
      simp only [γ_s, F_s, Pi.zero_apply, spinorToSO3_col0]

private lemma theorem3_bishop_l1_equiv (L : ℝ) (B : BishopCurvatureData L) :
    IsClosedBishopCurveInR3 L B ↔ BishopSpinorClosureConditions L B := by
  constructor
  · rintro ⟨γ, F, hB, hFrame, hPos⟩
    set a : ℝ → ℂ := fun s => ∑' m, chenI B.ψ m s
    set b : ℝ → ℂ := fun s => ∑' m, chenJ B.ψ m s
    have hS : IsSpinorCaratheodorySolution L B.ψ a b := theorem3_chen_caratheodory L B
    have hHier := theorem3_closure_hierarchy.2 L B γ F a b hB hS
    obtain ⟨hb, ha2⟩ := hHier.2.1.mp hFrame
    have hpos := hHier.2.2.mp hPos
    exact ⟨a, b, hS, hb, ha2, hpos⟩
  · rintro ⟨a, b, hS, hb, ha2, hpos⟩
    set F : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s => spinorToSO3 (a s) (b s)
    set γ : ℝ → Fin 3 → ℝ := fun s i => ∫ t in (0 : ℝ)..s, F t i 0
    have hB : IsBishopCaratheodorySolution B γ F := isBishopCaratheodorySolution_of_spinor B hS
    have hHier := theorem3_closure_hierarchy.2 L B γ F a b hB hS
    exact ⟨γ, F, hB, hHier.2.1.mpr ⟨hb, ha2⟩, hHier.2.2.mpr hpos⟩

-- ============================================================================
-- 5. Classical C¹ & Smooth C^∞ Bishop Correspondence (Conjunction 3)
-- ============================================================================

lemma hasDerivAt_matrix_entry {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {M : Matrix (Fin 3) (Fin 3) ℝ} {s : ℝ}
    (h : HasDerivAt F M s) (i j : Fin 3) :
    HasDerivAt (fun t => F t i j) (M i j) s :=
  hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j

lemma hasDerivAt_matrix_of_entries {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {M : Matrix (Fin 3) (Fin 3) ℝ} {s : ℝ}
    (h : ∀ i j : Fin 3, HasDerivAt (fun t => F t i j) (M i j) s) :
    HasDerivAt F M s := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have h1 : ∀ i : Fin 3, HasFDerivAt (fun t => F t i)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (M i)) s := fun i =>
    hasFDerivAt_pi.mpr (fun j => (h i j).hasFDerivAt)
  exact hasFDerivAt_pi.mpr h1

lemma hasDerivAt_spinorToSO3 {k₁ k₂ : ℝ → ℝ} {a b : ℝ → ℂ} {s : ℝ}
    (ha : HasDerivAt a (-(1 / 2 : ℂ) * complexCurvature k₁ k₂ s * starRingEnd ℂ (b s)) s)
    (hb : HasDerivAt b ((1 / 2 : ℂ) * complexCurvature k₁ k₂ s * starRingEnd ℂ (a s)) s) :
    HasDerivAt (fun t => spinorToSO3 (a t) (b t))
      (spinorToSO3 (a s) (b s) * bishopMatrix (k₁ s) (k₂ s)) s := by
  have ha_conj : HasDerivAt (fun t => starRingEnd ℂ (a t))
      (starRingEnd ℂ (-(1 / 2 : ℂ) * complexCurvature k₁ k₂ s * starRingEnd ℂ (b s))) s :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s ha
  have hb_conj : HasDerivAt (fun t => starRingEnd ℂ (b t))
      (starRingEnd ℂ ((1 / 2 : ℂ) * complexCurvature k₁ k₂ s * starRingEnd ℂ (a s))) s :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hb
  have hre : ∀ {f : ℝ → ℂ} {v : ℂ}, HasDerivAt f v s → HasDerivAt (fun t => (f t).re) v.re s :=
    fun hf => Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf
  have him : ∀ {f : ℝ → ℂ} {v : ℂ}, HasDerivAt f v s → HasDerivAt (fun t => (f t).im) v.im s :=
    fun hf => Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf
  have ha_conj_sq : HasDerivAt (fun t => starRingEnd ℂ (a t) ^ 2)
      (starRingEnd ℂ (-(1 / 2 : ℂ) * complexCurvature k₁ k₂ s * starRingEnd ℂ (b s)) *
        starRingEnd ℂ (a s) +
       starRingEnd ℂ (a s) *
        starRingEnd ℂ (-(1 / 2 : ℂ) * complexCurvature k₁ k₂ s * starRingEnd ℂ (b s))) s := by
    simpa [sq] using ha_conj.mul ha_conj
  have hb_sq : HasDerivAt (fun t => b t ^ 2)
      (((1 / 2 : ℂ) * complexCurvature k₁ k₂ s * starRingEnd ℂ (a s)) * b s +
       b s * ((1 / 2 : ℂ) * complexCurvature k₁ k₂ s * starRingEnd ℂ (a s))) s := by
    simpa [sq] using hb.mul hb
  refine hasDerivAt_matrix_of_entries (fun i j => ?_)
  match i, j with
  | 0, 0 =>
    have hnorm : (fun t => spinorToSO3 (a t) (b t) 0 0) =
        fun t => (a t * starRingEnd ℂ (a t) - b t * starRingEnd ℂ (b t)).re := by
      ext t
      simp [spinorToSO3, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    rw [hnorm]
    have hd := hre ((ha.mul ha_conj).sub (hb.mul hb_conj))
    convert hd using 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, bishopMatrix, spinorToSO3, complexCurvature]
    ring
  | 0, 1 =>
    have hd := (hre (ha.mul hb)).const_mul (-2 : ℝ)
    convert hd using 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, bishopMatrix, spinorToSO3, complexCurvature,
      Complex.normSq_apply]
    ring
  | 0, 2 =>
    have hd := (him (ha.mul hb)).const_mul (-2 : ℝ)
    convert hd using 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, bishopMatrix, spinorToSO3, complexCurvature,
      Complex.normSq_apply]
    ring
  | 1, 0 =>
    have hd := (hre (ha_conj.mul hb)).const_mul (2 : ℝ)
    convert hd using 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, bishopMatrix, spinorToSO3, complexCurvature, sq]
    ring
  | 1, 1 =>
    have hd := hre (ha_conj_sq.sub hb_sq)
    convert hd using 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, bishopMatrix, spinorToSO3, complexCurvature]
    ring
  | 1, 2 =>
    have hd := (him (ha_conj_sq.add hb_sq)).neg
    convert hd using 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, bishopMatrix, spinorToSO3, complexCurvature]
    ring
  | 2, 0 =>
    have hd := (him (ha_conj.mul hb)).const_mul (2 : ℝ)
    convert hd using 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, bishopMatrix, spinorToSO3, complexCurvature, sq]
    ring
  | 2, 1 =>
    have hd := him (ha_conj_sq.sub hb_sq)
    convert hd using 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, bishopMatrix, spinorToSO3, complexCurvature]
    ring
  | 2, 2 =>
    have hd := hre (ha_conj_sq.add hb_sq)
    convert hd using 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, bishopMatrix, spinorToSO3, complexCurvature]
    ring

private lemma isBishopSolution_of_spinor {L : ℝ} (B : BishopCurvatureData L)
    {a b : ℝ → ℂ} (hS : IsSpinorSolution B.ψ a b) :
    IsBishopSolution B
      (fun s i => ∫ t in (0 : ℝ)..s, spinorToSO3 (a t) (b t) i 0)
      (fun s => spinorToSO3 (a s) (b s)) := by
  obtain ⟨ha0, hb0, hsu2, ha_deriv, hb_deriv⟩ := hS
  have ha_cont : Continuous a := continuous_iff_continuousAt.mpr (fun s => (ha_deriv s).continuousAt)
  have hb_cont : Continuous b := continuous_iff_continuousAt.mpr (fun s => (hb_deriv s).continuousAt)
  refine ⟨?_, ?_, fun s => isSO3_spinorToSO3 (hsu2 s),
    fun s => hasDerivAt_spinorToSO3 (ha_deriv s) (hb_deriv s), ?_⟩
  · dsimp only; rw [ha0, hb0]; exact spinorToSO3_one_zero
  · ext i; simp
  · intro s i
    have hF_cont : Continuous (fun t => spinorToSO3 (a t) (b t) i 0) := by
      have ha_conj_cont : Continuous (fun t => starRingEnd ℂ (a t)) :=
        Complex.continuous_conj.comp ha_cont
      match i with
      | 0 => exact (Complex.continuous_normSq.comp ha_cont).sub (Complex.continuous_normSq.comp hb_cont)
      | 1 => exact continuous_const.mul (Complex.continuous_re.comp (ha_conj_cont.mul hb_cont))
      | 2 => exact continuous_const.mul (Complex.continuous_im.comp (ha_conj_cont.mul hb_cont))
    exact intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable 0 s)
      (hF_cont.stronglyMeasurableAtFilter volume (nhds s)) hF_cont.continuousAt

lemma isBishopCaratheodorySolution_of_classical {L : ℝ} (B : BishopCurvatureData L)
    (hk₁ : Continuous B.k₁) (hk₂ : Continuous B.k₂)
    {γ : ℝ → Fin 3 → ℝ} {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (h : IsBishopSolution B γ F) :
    IsBishopCaratheodorySolution B γ F := by
  obtain ⟨hF0, hγ0, hSO3, hFderiv, hγderiv⟩ := h
  have hFij_cont : ∀ i j : Fin 3, Continuous (fun t => F t i j) := fun i j =>
    continuous_iff_continuousAt.mpr (fun s => (hasDerivAt_matrix_entry (hFderiv s) i j).continuousAt)
  have hF_cont : Continuous F :=
    continuous_pi (fun i => continuous_pi (fun j => hFij_cont i j))
  refine ⟨hF0, hγ0, hF_cont.continuousOn, fun s _ => hSO3 s, ?_, ?_⟩
  · intro s _ i j
    have hderiv_ij : ∀ t, HasDerivAt (fun x => F x i j)
        ((F t * bishopMatrix (B.k₁ t) (B.k₂ t)) i j) t :=
      fun t => hasDerivAt_matrix_entry (hFderiv t) i j
    have hcont_rhs : Continuous (fun t => (F t * bishopMatrix (B.k₁ t) (B.k₂ t)) i j) := by
      simp_rw [Matrix.mul_apply]
      refine continuous_finset_sum _ (fun k _ => ?_)
      have hΩ : Continuous (fun t => bishopMatrix (B.k₁ t) (B.k₂ t) k j) := by
        match k, j with
        | 0, 0 => exact continuous_const
        | 0, 1 => exact hk₁.neg
        | 0, 2 => exact hk₂.neg
        | 1, 0 => exact hk₁
        | 1, 1 => exact continuous_const
        | 1, 2 => exact continuous_const
        | 2, 0 => exact hk₂
        | 2, 1 => exact continuous_const
        | 2, 2 => exact continuous_const
      exact (hFij_cont i k).mul hΩ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv_ij t)
      (hcont_rhs.intervalIntegrable 0 s)
    rw [hF0] at hftc
    linarith
  · intro s _ i
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hγderiv t i)
      ((hFij_cont i 0).intervalIntegrable 0 s)
    rw [hγ0] at hftc
    simpa using hftc.symm

private lemma isSpinorCaratheodorySolution_of_classical {L : ℝ} {ψ : ℝ → ℂ}
    (hψ : Continuous ψ) {a b : ℝ → ℂ} (hS : IsSpinorSolution ψ a b) :
    IsSpinorCaratheodorySolution L ψ a b := by
  obtain ⟨ha0, hb0, hsu2, ha_deriv, hb_deriv⟩ := hS
  have ha_cont : Continuous a := continuous_iff_continuousAt.mpr (fun s => (ha_deriv s).continuousAt)
  have hb_cont : Continuous b := continuous_iff_continuousAt.mpr (fun s => (hb_deriv s).continuousAt)
  refine ⟨ha0, hb0, ha_cont.continuousOn, hb_cont.continuousOn, fun s _ => hsu2 s, ?_, ?_⟩
  · intro s _
    have hcont : Continuous (fun t => -(1 / 2 : ℂ) * ψ t * starRingEnd ℂ (b t)) :=
      (continuous_const.mul hψ).mul (Complex.continuous_conj.comp hb_cont)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ha_deriv t)
      (hcont.intervalIntegrable 0 s)
    have hmul : ∫ t in (0 : ℝ)..s, -(1 / 2 : ℂ) * ψ t * starRingEnd ℂ (b t) =
        -(1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (b t) := by
      simp only [mul_assoc]
      exact intervalIntegral.integral_const_mul _ _
    rw [hmul, ha0] at hftc
    linear_combination -hftc
  · intro s _
    have hcont : Continuous (fun t => (1 / 2 : ℂ) * ψ t * starRingEnd ℂ (a t)) :=
      (continuous_const.mul hψ).mul (Complex.continuous_conj.comp ha_cont)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hb_deriv t)
      (hcont.intervalIntegrable 0 s)
    have hmul : ∫ t in (0 : ℝ)..s, (1 / 2 : ℂ) * ψ t * starRingEnd ℂ (a t) =
        (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (a t) := by
      simp only [mul_assoc]
      exact intervalIntegral.integral_const_mul _ _
    rw [hmul, hb0] at hftc
    linear_combination -hftc

private lemma contDiff_spinor_of_smooth {ψ a b : ℝ → ℂ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hS : IsSpinorSolution ψ a b) :
    ContDiff ℝ (⊤ : ℕ∞) a ∧ ContDiff ℝ (⊤ : ℕ∞) b := by
  obtain ⟨_, _, _, ha_deriv, hb_deriv⟩ := hS
  have ha_diff : Differentiable ℝ a := fun s => (ha_deriv s).differentiableAt
  have hb_diff : Differentiable ℝ b := fun s => (hb_deriv s).differentiableAt
  have hda : deriv a = fun s => -(1 / 2 : ℂ) * ψ s * starRingEnd ℂ (b s) := by
    ext s; exact (ha_deriv s).deriv
  have hdb : deriv b = fun s => (1 / 2 : ℂ) * ψ s * starRingEnd ℂ (a s) := by
    ext s; exact (hb_deriv s).deriv
  have hind : ∀ n : ℕ, ContDiff ℝ (n : ℕ∞) a ∧ ContDiff ℝ (n : ℕ∞) b := by
    intro n
    induction n with
    | zero =>
      exact ⟨contDiff_zero.mpr ha_diff.continuous, contDiff_zero.mpr hb_diff.continuous⟩
    | succ n ih =>
      have hcast : (((n + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = ((n : ℕ∞) : WithTop ℕ∞) + 1 := by
        norm_cast
      have hle : ((n : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
        WithTop.coe_le_coe.mpr le_top
      constructor
      · rw [hcast, contDiff_succ_iff_deriv]
        refine ⟨ha_diff, fun h => by simp at h, ?_⟩
        rw [hda]
        exact (contDiff_const.mul (hψ.of_le hle)).mul
          (Complex.conjCLE.contDiff.comp ih.2)
      · rw [hcast, contDiff_succ_iff_deriv]
        refine ⟨hb_diff, fun h => by simp at h, ?_⟩
        rw [hdb]
        exact (contDiff_const.mul (hψ.of_le hle)).mul
          (Complex.conjCLE.contDiff.comp ih.1)
  exact ⟨contDiff_infty.mpr (fun n => (hind n).1), contDiff_infty.mpr (fun n => (hind n).2)⟩

private lemma contDiff_spinorToSO3 {a b : ℝ → ℂ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hb : ContDiff ℝ (⊤ : ℕ∞) b) :
    ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun s => spinorToSO3 (a s) (b s) i j) := by
  have ha_conj : ContDiff ℝ (⊤ : ℕ∞) (fun s => starRingEnd ℂ (a s)) :=
    Complex.conjCLE.contDiff.comp ha
  have hre : ∀ {f : ℝ → ℂ}, ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) (fun s => (f s).re) :=
    fun hf => Complex.reCLM.contDiff.comp hf
  have him : ∀ {f : ℝ → ℂ}, ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) (fun s => (f s).im) :=
    fun hf => Complex.imCLM.contDiff.comp hf
  intro i j
  match i, j with
  | 0, 0 =>
    have hEq : (fun s => spinorToSO3 (a s) (b s) 0 0) =
        fun s => ((a s).re * (a s).re + (a s).im * (a s).im) -
                 ((b s).re * (b s).re + (b s).im * (b s).im) := by
      ext s; simp [spinorToSO3, Complex.normSq_apply]
    rw [hEq]
    exact (((hre ha).mul (hre ha)).add ((him ha).mul (him ha))).sub
      (((hre hb).mul (hre hb)).add ((him hb).mul (him hb)))
  | 0, 1 => exact contDiff_const.mul (hre (ha.mul hb))
  | 0, 2 => exact contDiff_const.mul (him (ha.mul hb))
  | 1, 0 => exact contDiff_const.mul (hre (ha_conj.mul hb))
  | 1, 1 => exact hre ((ha_conj.pow 2).sub (hb.pow 2))
  | 1, 2 => exact (him ((ha_conj.pow 2).add (hb.pow 2))).neg
  | 2, 0 => exact contDiff_const.mul (him (ha_conj.mul hb))
  | 2, 1 => exact him ((ha_conj.pow 2).sub (hb.pow 2))
  | 2, 2 => exact hre ((ha_conj.pow 2).add (hb.pow 2))

private lemma contDiff_of_hasDerivAt_smooth {f g : ℝ → ℝ}
    (hderiv : ∀ s, HasDerivAt f (g s) s) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) f :=
  contDiff_infty_iff_deriv.mpr
    ⟨fun s => (hderiv s).differentiableAt, by rwa [show deriv f = g from funext fun s => (hderiv s).deriv]⟩

private lemma theorem3_bishop_smooth_equiv (L : ℝ) (B : BishopCurvatureData L)
    (hk₁ : ContDiff ℝ (⊤ : ℕ∞) B.k₁) (hk₂ : ContDiff ℝ (⊤ : ℕ∞) B.k₂) :
    IsSmoothClosedBishopCurveInR3 L B ↔ BishopSpinorClosureConditions L B := by
  constructor
  · rintro ⟨γ, F, _, _, hB, hFrame, hPos⟩
    have hCar := isBishopCaratheodorySolution_of_classical B hk₁.continuous hk₂.continuous hB
    exact (theorem3_bishop_l1_equiv L B).mp ⟨γ, F, hCar, hFrame, hPos⟩
  · intro hSpin
    obtain ⟨γ₀, F₀, hB₀, hFrame₀, hPos₀⟩ := (theorem3_bishop_l1_equiv L B).mpr hSpin
    set a : ℝ → ℂ := fun s => ∑' m, chenI B.ψ m s
    set b : ℝ → ℂ := fun s => ∑' m, chenJ B.ψ m s
    have hS : IsSpinorSolution B.ψ a b := theorem3_chen_classical_bishop L B hk₁ hk₂
    have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) B.ψ := by
      unfold BishopCurvatureData.ψ complexCurvature
      exact (Complex.ofRealCLM.contDiff.comp hk₁).add
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hk₂))
    obtain ⟨ha_smooth, hb_smooth⟩ := contDiff_spinor_of_smooth hψ_smooth hS
    set F : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s => spinorToSO3 (a s) (b s)
    set γ : ℝ → Fin 3 → ℝ := fun s i => ∫ t in (0 : ℝ)..s, F t i 0
    have hB : IsBishopSolution B γ F := isBishopSolution_of_spinor B hS
    have hF_smooth : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun s => F s i j) :=
      contDiff_spinorToSO3 ha_smooth hb_smooth
    have hγ_smooth : ContDiff ℝ (⊤ : ℕ∞) γ :=
      contDiff_pi.mpr (fun i => contDiff_of_hasDerivAt_smooth (fun s => hB.2.2.2.2 s i) (hF_smooth i 0))
    have hCar : IsBishopCaratheodorySolution B γ F :=
      isBishopCaratheodorySolution_of_classical B hk₁.continuous hk₂.continuous hB
    have ⟨hFeq, hγeq⟩ := bishop_caratheodory_unique B hCar hB₀
    have h0L : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_refl 0, le_of_lt B.hL⟩
    have hLL : L ∈ Set.Icc 0 L := ⟨le_of_lt B.hL, le_refl L⟩
    have hFrame : BishopFrameClosed F L B.θ_B := by
      unfold BishopFrameClosed at hFrame₀ ⊢
      rw [hFeq L hLL, hFeq 0 h0L]; exact hFrame₀
    have hPos : PositionClosed γ L := by
      unfold PositionClosed at hPos₀ ⊢
      rw [hγeq L hLL, hγeq 0 h0L]; exact hPos₀
    exact ⟨γ, F, hγ_smooth, hF_smooth, hB, hFrame, hPos⟩

-- ============================================================================
-- 6. Frenet-Serret ↔ Bishop Gauge Transformation (Conjunction 1)
-- ============================================================================

lemma bishopHolonomyMatrix_zero : bishopHolonomyMatrix 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bishopHolonomyMatrix]

private lemma bishopHolonomyMatrix_mul (θ₁ θ₂ : ℝ) :
    bishopHolonomyMatrix θ₁ * bishopHolonomyMatrix θ₂ = bishopHolonomyMatrix (θ₁ + θ₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bishopHolonomyMatrix, Matrix.mul_apply, Fin.sum_univ_three,
      Real.cos_add, Real.sin_add] <;> ring

lemma isSO3_bishopHolonomyMatrix (θ : ℝ) : IsSO3 (bishopHolonomyMatrix θ) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bishopHolonomyMatrix, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    · linear_combination Real.cos_sq_add_sin_sq θ
    · ring
    · ring
    · linear_combination Real.cos_sq_add_sin_sq θ
  · rw [Matrix.det_fin_three]
    simp [bishopHolonomyMatrix]
    linear_combination Real.cos_sq_add_sin_sq θ

lemma isSO3_mul {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsSO3 A) (hB : IsSO3 B) :
    IsSO3 (A * B) := by
  constructor
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.transpose A B,
      hA.1, Matrix.one_mul, hB.1]
  · rw [Matrix.det_mul, hA.2, hB.2, mul_one]

private lemma hasDerivAt_bishopPhase {τ : ℝ → ℝ} (hτ : Continuous τ) (s : ℝ) :
    HasDerivAt (bishopPhase τ) (τ s) s :=
  intervalIntegral.integral_hasDerivAt_right (hτ.intervalIntegrable 0 s)
    (hτ.stronglyMeasurableAtFilter volume (nhds s)) hτ.continuousAt

private lemma bishopPhase_add_period {L : ℝ} (D : CurvatureTorsionData L) (s : ℝ) :
    bishopPhase D.τ (s + L) = bishopPhase D.τ L + bishopPhase D.τ s := by
  unfold bishopPhase
  have hcont := D.hτ_smooth.continuous
  have h1 := hcont.intervalIntegrable (μ := volume) 0 L
  have h2 := hcont.intervalIntegrable (μ := volume) L (s + L)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  congr 1
  have hshift := intervalIntegral.integral_comp_add_right D.τ L (a := 0) (b := s)
  simp only [zero_add] at hshift
  rw [← hshift]
  exact intervalIntegral.integral_congr (fun t _ => D.hτ_periodic t)

/-- Canonical `BishopCurvatureData L` lifted from smooth Frenet-Serret data `D`. -/
noncomputable def frenetToBishopData {L : ℝ} (D : CurvatureTorsionData L) :
    BishopCurvatureData L where
  hL := D.hL
  k₁ := fun s => (complexBishopCurvature D s).re
  k₂ := fun s => (complexBishopCurvature D s).im
  θ_B := bishopHolonomy D.τ L
  hk₁_int := by
    have hφ : Continuous (bishopPhase D.τ) :=
      continuous_iff_continuousAt.mpr (fun s => (hasDerivAt_bishopPhase D.hτ_smooth.continuous s).continuousAt)
    have hψ : Continuous (complexBishopCurvature D) :=
      (Complex.continuous_ofReal.comp D.hκ_smooth.continuous).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hφ)))
    exact (Complex.continuous_re.comp hψ).continuousOn.integrableOn_Icc
  hk₂_int := by
    have hφ : Continuous (bishopPhase D.τ) :=
      continuous_iff_continuousAt.mpr (fun s => (hasDerivAt_bishopPhase D.hτ_smooth.continuous s).continuousAt)
    have hψ : Continuous (complexBishopCurvature D) :=
      (Complex.continuous_ofReal.comp D.hκ_smooth.continuous).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hφ)))
    exact (Complex.continuous_im.comp hψ).continuousOn.integrableOn_Icc
  hψ_quasiperiodic := by
    intro s
    have hreim : ∀ x, complexCurvature (fun t => (complexBishopCurvature D t).re)
        (fun t => (complexBishopCurvature D t).im) x = complexBishopCurvature D x :=
      fun x => by
        unfold complexCurvature
        rw [mul_comm Complex.I]
        exact Complex.re_add_im (complexBishopCurvature D x)
    rw [hreim, hreim]
    unfold complexBishopCurvature bishopHolonomy
    rw [D.hκ_periodic s, bishopPhase_add_period D s]
    push_cast
    rw [show Complex.I * ((bishopPhase D.τ L : ℂ) + (bishopPhase D.τ s : ℂ)) =
        Complex.I * (bishopPhase D.τ L : ℂ) + Complex.I * (bishopPhase D.τ s : ℂ) by ring,
      Complex.exp_add]
    have hneg : -Complex.I * -(bishopPhase D.τ L : ℂ) = Complex.I * (bishopPhase D.τ L : ℂ) := by ring
    unfold bishopPhase at hneg ⊢
    rw [hneg]
    ring

lemma frenetToBishopData_psi {L : ℝ} (D : CurvatureTorsionData L) :
    (frenetToBishopData D).ψ = complexBishopCurvature D := by
  ext s
  change ((complexBishopCurvature D s).re : ℂ) + Complex.I * ((complexBishopCurvature D s).im : ℂ) =
    complexBishopCurvature D s
  rw [mul_comm Complex.I]
  exact Complex.re_add_im (complexBishopCurvature D s)

lemma frenetToBishopData_k1_k2 {L : ℝ} (D : CurvatureTorsionData L) (s : ℝ) :
    (frenetToBishopData D).k₁ s = D.κ s * Real.cos (bishopPhase D.τ s) ∧
    (frenetToBishopData D).k₂ s = D.κ s * Real.sin (bishopPhase D.τ s) := by
  have hexp : complexBishopCurvature D s =
      (D.κ s : ℂ) * (↑(Real.cos (bishopPhase D.τ s)) + ↑(Real.sin (bishopPhase D.τ s)) * Complex.I) := by
    unfold complexBishopCurvature
    rw [mul_comm Complex.I, Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  constructor
  · change (complexBishopCurvature D s).re = _
    rw [hexp]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  · change (complexBishopCurvature D s).im = _
    rw [hexp]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]

lemma hasDerivAt_matrix_mul {A B : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {A' B' : Matrix (Fin 3) (Fin 3) ℝ} {s : ℝ}
    (hA : HasDerivAt A A' s) (hB : HasDerivAt B B' s) :
    HasDerivAt (fun t => A t * B t) (A' * B s + A s * B') s := by
  refine hasDerivAt_matrix_of_entries (fun i j => ?_)
  have hsum : HasDerivAt (fun t => ∑ k : Fin 3, A t i k * B t k j)
      (∑ k : Fin 3, (A' i k * B s k j + A s i k * B' k j)) s := by
    simpa using HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3)))
      (fun k _ => (hasDerivAt_matrix_entry hA i k).mul (hasDerivAt_matrix_entry hB k j))
  convert hsum using 1
  simp [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

lemma hasDerivAt_bishopHolonomyMatrix {φ : ℝ → ℝ} {φ' s : ℝ}
    (hφ : HasDerivAt φ φ' s) :
    HasDerivAt (fun t => bishopHolonomyMatrix (φ t))
      (bishopHolonomyMatrix (φ s) * !![0, 0, 0; 0, 0, -φ'; 0, φ', 0]) s := by
  refine hasDerivAt_matrix_of_entries (fun i j => ?_)
  match i, j with
  | 0, 0 =>
    convert hasDerivAt_const s (1 : ℝ) using 1
    simp [bishopHolonomyMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  | 0, 1 =>
    convert hasDerivAt_const s (0 : ℝ) using 1
    simp [bishopHolonomyMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  | 0, 2 =>
    convert hasDerivAt_const s (0 : ℝ) using 1
    simp [bishopHolonomyMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  | 1, 0 =>
    convert hasDerivAt_const s (0 : ℝ) using 1
    simp [bishopHolonomyMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  | 1, 1 =>
    convert (Real.hasDerivAt_cos (φ s)).comp s hφ using 1
    simp [bishopHolonomyMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  | 1, 2 =>
    convert ((Real.hasDerivAt_sin (φ s)).comp s hφ).neg using 1
    simp [bishopHolonomyMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  | 2, 0 =>
    convert hasDerivAt_const s (0 : ℝ) using 1
    simp [bishopHolonomyMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  | 2, 1 =>
    convert (Real.hasDerivAt_sin (φ s)).comp s hφ using 1
    simp [bishopHolonomyMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  | 2, 2 =>
    convert (Real.hasDerivAt_cos (φ s)).comp s hφ using 1
    simp [bishopHolonomyMatrix, Matrix.mul_apply, Fin.sum_univ_three]

lemma gauge_frenet_to_bishop {L : ℝ} (D : CurvatureTorsionData L)
    {γ : ℝ → Fin 3 → ℝ} {F_FS : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hFS : IsFrenetSolution D γ F_FS) :
    IsBishopSolution (frenetToBishopData D) γ
      (fun s => F_FS s * bishopHolonomyMatrix (-bishopPhase D.τ s)) := by
  obtain ⟨hF0, hγ0, hSO3, hFderiv, hγderiv⟩ := hFS
  refine ⟨?_, hγ0, fun s => isSO3_mul (hSO3 s) (isSO3_bishopHolonomyMatrix _), ?_, ?_⟩
  · simp [hF0, bishopPhase, bishopHolonomyMatrix_zero]
  · intro s
    have hφ := (hasDerivAt_bishopPhase D.hτ_smooth.continuous s).neg
    have hR := hasDerivAt_bishopHolonomyMatrix hφ
    have hprod := hasDerivAt_matrix_mul (hFderiv s) hR
    convert hprod using 1
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add]
    congr 1
    have ⟨hk1, hk2⟩ := frenetToBishopData_k1_k2 D s
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bishopHolonomyMatrix, frenetMatrix, bishopMatrix, hk1, hk2,
        Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_three,
        Real.cos_neg, Real.sin_neg] <;>
      (first
        | (ring; done)
        | linear_combination D.κ s * Real.cos_sq_add_sin_sq (bishopPhase D.τ s))
  · intro s i
    dsimp only
    have hcol : (F_FS s * bishopHolonomyMatrix (-bishopPhase D.τ s)) i 0 = F_FS s i 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_three, bishopHolonomyMatrix]
    rw [hcol]
    exact hγderiv s i

lemma gauge_bishop_to_frenet {L : ℝ} (D : CurvatureTorsionData L)
    {γ : ℝ → Fin 3 → ℝ} {F_B : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hB : IsBishopSolution (frenetToBishopData D) γ F_B) :
    IsFrenetSolution D γ (fun s => F_B s * bishopHolonomyMatrix (bishopPhase D.τ s)) := by
  obtain ⟨hF0, hγ0, hSO3, hFderiv, hγderiv⟩ := hB
  refine ⟨?_, hγ0, fun s => isSO3_mul (hSO3 s) (isSO3_bishopHolonomyMatrix _), ?_, ?_⟩
  · simp [hF0, bishopPhase, bishopHolonomyMatrix_zero]
  · intro s
    have hφ := hasDerivAt_bishopPhase D.hτ_smooth.continuous s
    have hR := hasDerivAt_bishopHolonomyMatrix hφ
    have hprod := hasDerivAt_matrix_mul (hFderiv s) hR
    convert hprod using 1
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add]
    congr 1
    have ⟨hk1, hk2⟩ := frenetToBishopData_k1_k2 D s
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bishopHolonomyMatrix, frenetMatrix, bishopMatrix, hk1, hk2,
        Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_three] <;>
      (first
        | (ring; done)
        | linear_combination D.κ s * Real.cos_sq_add_sin_sq (bishopPhase D.τ s))
  · intro s i
    dsimp only
    have hcol : (F_B s * bishopHolonomyMatrix (bishopPhase D.τ s)) i 0 = F_B s i 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_three, bishopHolonomyMatrix]
    rw [hcol]
    exact hγderiv s i

private lemma theorem3_solves_frenet : SolvesClosedCurveProblem SpinorClosureConditions := by
  intro L D
  set B := frenetToBishopData D
  have hφ_cont : Continuous (bishopPhase D.τ) :=
    continuous_iff_continuousAt.mpr (fun s => (hasDerivAt_bishopPhase D.hτ_smooth.continuous s).continuousAt)
  have hψ_cont : Continuous (complexBishopCurvature D) :=
    (Complex.continuous_ofReal.comp D.hκ_smooth.continuous).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hφ_cont)))
  have hk₁_cont : Continuous B.k₁ := Complex.continuous_re.comp hψ_cont
  have hk₂_cont : Continuous B.k₂ := Complex.continuous_im.comp hψ_cont
  have hBψ : B.ψ = complexBishopCurvature D := frenetToBishopData_psi D
  constructor
  · rintro ⟨γ, F_FS, hFS, hFrame, hPos⟩
    set F_B : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun s => F_FS s * bishopHolonomyMatrix (-bishopPhase D.τ s)
    have hBsol : IsBishopSolution B γ F_B := gauge_frenet_to_bishop D hFS
    have hBcar : IsBishopCaratheodorySolution B γ F_B :=
      isBishopCaratheodorySolution_of_classical B hk₁_cont hk₂_cont hBsol
    have hBframe : BishopFrameClosed F_B L B.θ_B := by
      unfold BishopFrameClosed
      have h0 : F_B 0 = F_FS 0 := by simp [F_B, bishopPhase, bishopHolonomyMatrix_zero]
      have hL_eq : -bishopPhase D.τ L = B.θ_B := rfl
      rw [h0, ← hL_eq]
      dsimp only [F_B]
      rw [hFrame]
    set a : ℝ → ℂ := fun s => ∑' m, chenI (complexBishopCurvature D) m s
    set b : ℝ → ℂ := fun s => ∑' m, chenJ (complexBishopCurvature D) m s
    have hS : IsSpinorSolution (complexBishopCurvature D) a b :=
      theorem3_chen_classical_frenet L D
    have hScar : IsSpinorCaratheodorySolution L B.ψ a b := by
      rw [hBψ]
      exact isSpinorCaratheodorySolution_of_classical hψ_cont hS
    have hHier := theorem3_closure_hierarchy.2 L B γ F_B a b hBcar hScar
    obtain ⟨hb, ha2⟩ := hHier.2.1.mp hBframe
    have hpos := hHier.2.2.mp hPos
    exact ⟨a, b, hS, hb, ha2, hpos⟩
  · rintro ⟨a, b, hS, hb, ha2, hpos⟩
    have hS' : IsSpinorSolution B.ψ a b := by rw [hBψ]; exact hS
    have hScar : IsSpinorCaratheodorySolution L B.ψ a b :=
      isSpinorCaratheodorySolution_of_classical (by rw [hBψ]; exact hψ_cont) hS'
    set F_B : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s => spinorToSO3 (a s) (b s)
    set γ : ℝ → Fin 3 → ℝ := fun s i => ∫ t in (0 : ℝ)..s, F_B t i 0
    have hBsol : IsBishopSolution B γ F_B := isBishopSolution_of_spinor B hS'
    have hBcar : IsBishopCaratheodorySolution B γ F_B :=
      isBishopCaratheodorySolution_of_classical B hk₁_cont hk₂_cont hBsol
    have hHier := theorem3_closure_hierarchy.2 L B γ F_B a b hBcar hScar
    have hBframe : BishopFrameClosed F_B L B.θ_B := hHier.2.1.mpr ⟨hb, ha2⟩
    have hPos : PositionClosed γ L := hHier.2.2.mpr hpos
    set F_FS : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun s => F_B s * bishopHolonomyMatrix (bishopPhase D.τ s)
    have hFS : IsFrenetSolution D γ F_FS := gauge_bishop_to_frenet D hBsol
    have hFrame : FrameClosed F_FS L := by
      unfold FrameClosed
      unfold BishopFrameClosed at hBframe
      have h0 : F_FS 0 = F_B 0 := by simp [F_FS, bishopPhase, bishopHolonomyMatrix_zero]
      have hθ : B.θ_B + bishopPhase D.τ L = 0 := by
        change -(∫ ξ in (0 : ℝ)..L, D.τ ξ) + (∫ ξ in (0 : ℝ)..L, D.τ ξ) = 0; ring
      rw [h0]
      simp only [F_FS, hBframe, Matrix.mul_assoc, bishopHolonomyMatrix_mul, hθ,
        bishopHolonomyMatrix_zero, Matrix.mul_one]
    exact ⟨γ, F_FS, hFS, hFrame, hPos⟩

/-- **Full Theorem 3 (Global `SU(2)` Spinor & Chen Iterated-Integral Characterization):**
    Combines Conjunctions 1–4 (`Proof_T3_Equiv`) with Conjunctions 5–8
    (`Proof_T3_ChenBounds`, `Proof_T3_SpinorODE`). -/
theorem theorem3_spinor_characterization_full : Theorem3_SpinorCharacterization_Statement :=
  ⟨theorem3_solves_frenet,
   theorem3_bishop_l1_equiv,
   theorem3_bishop_smooth_equiv,
   theorem3_closure_hierarchy,
   theorem3_chen_convergence_and_tail,
   theorem3_chen_caratheodory,
   theorem3_chen_classical_frenet,
   theorem3_chen_classical_bishop⟩

end DG26.ProofT3Equiv

