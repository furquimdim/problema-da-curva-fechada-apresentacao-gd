import TheoremStatements
import Proof_T3_ChenBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Proof of Theorem 3 Conjunctions 6, 7, and 8: Chen Series Solutions of the Spinor ODE (DG-26)

Proves directly against the immutable `TheoremStatements.lean` (`Statements/`):
- `theorem3_chen_caratheodory`: Carathéodory `L¹([0, L])` solution for general `BishopCurvatureData L`;
- `theorem3_chen_classical_frenet`: classical `C¹` solution for smooth `CurvatureTorsionData L`;
- `theorem3_chen_classical_bishop`: classical `C¹` solution for smooth `BishopCurvatureData L`.
-/

open MeasureTheory DG26.TheoremStatements DG26.ProofT3ChenBounds

namespace DG26.ProofT3SpinorODE

-- ============================================================================
-- 1. Initial Values and SU(2) Algebraic Criterion
-- ============================================================================

private lemma chenI_zero_at_zero (ψ : ℝ → ℂ) : chenI ψ 0 0 = 1 := rfl

private lemma chenI_succ_at_zero (ψ : ℝ → ℂ) (m : ℕ) : chenI ψ (m + 1) 0 = 0 := by
  change -(1 / 2 : ℂ) * ∫ t in (0 : ℝ)..0, ψ t * starRingEnd ℂ (chenJ ψ m t) = 0
  simp

private lemma chenJ_at_zero (ψ : ℝ → ℂ) : ∀ m : ℕ, chenJ ψ m 0 = 0
  | 0 => by
      change (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..0, ψ t = 0
      simp
  | m + 1 => by
      change (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..0, ψ t * starRingEnd ℂ (chenI ψ (m + 1) t) = 0
      simp

private lemma tsum_chenI_zero (ψ : ℝ → ℂ) : (∑' m, chenI ψ m 0) = 1 := by
  rw [tsum_eq_single 0]
  · exact chenI_zero_at_zero ψ
  · intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    exact chenI_succ_at_zero ψ k

private lemma tsum_chenJ_zero (ψ : ℝ → ℂ) : (∑' m, chenJ ψ m 0) = 0 := by
  simp [chenJ_at_zero]

private lemma chenJ_eq_integral (ψ : ℝ → ℂ) (m : ℕ) (s : ℝ) :
    chenJ ψ m s = (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (chenI ψ m t) := by
  cases m with
  | zero =>
      change (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t =
        (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (1 : ℂ)
      simp
  | succ k => rfl

private lemma isSU2_su2Matrix_of_mul_conj_add {a b : ℂ}
    (h : a * starRingEnd ℂ a + b * starRingEnd ℂ b = 1) :
    IsSU2 (su2Matrix a b) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [su2Matrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.one_apply]
    · linear_combination h
    · ring
    · ring
    · linear_combination h
  · simp [su2Matrix, Matrix.det_fin_two]
    linear_combination h

-- ============================================================================
-- 2. Unified Weierstrass M-Test & Dominated Convergence on `[c, d]` (c ≤ 0 ≤ d)
-- ============================================================================

private lemma tendsto_integral_psi_conj_partial_sum
    {ψ : ℝ → ℂ} {c d : ℝ} (hc : c ≤ 0) (hd : 0 ≤ d)
    (hψ : IntegrableOn ψ (Set.Icc c d) volume)
    {f : ℕ → ℝ → ℂ} {u : ℕ → ℝ} (hu : Summable u)
    (hf_cont : ∀ m, ContinuousOn (f m) (Set.Icc c d))
    (hf_le : ∀ m, ∀ t ∈ Set.Icc c d, ‖f m t‖ ≤ u m)
    {s : ℝ} (hs : s ∈ Set.Icc c d) :
    Filter.Tendsto
      (fun N => ∑ m ∈ Finset.range N, ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (f m t))
      Filter.atTop
      (nhds (∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (∑' m, f m t))) := by
  have h0 : (0 : ℝ) ∈ Set.Icc c d := ⟨hc, hd⟩
  have hsub : Set.uIoc (0 : ℝ) s ⊆ Set.Icc c d :=
    fun t ht => ⟨le_trans (le_min h0.1 hs.1) (le_of_lt ht.1), le_trans ht.2 (max_le h0.2 hs.2)⟩
  have hhs : HasSum (fun m => ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (f m t))
      (∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (∑' m, f m t)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m t => ‖ψ t‖ * u m) ?_ ?_ ?_ ?_ ?_
    · intro m
      exact ((hψ.mul_continuousOn (Complex.continuous_conj.comp_continuousOn (hf_cont m))
        isCompact_Icc).mono_set hsub).aestronglyMeasurable
    · intro m
      refine Filter.Eventually.of_forall (fun t ht => ?_)
      simp only [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (hf_le m t (hsub ht)) (norm_nonneg _)
    · exact Filter.Eventually.of_forall (fun t _ => hu.mul_left ‖ψ t‖)
    · have hOn : IntegrableOn (fun t => ‖ψ t‖ * ∑' m, u m) (Set.Icc c d) volume :=
        hψ.norm.mul_const (∑' m, u m)
      simpa only [tsum_mul_left] using (hOn.mono_set (Set.uIcc_subset_Icc h0 hs)).intervalIntegrable
    · refine Filter.Eventually.of_forall (fun t ht => ?_)
      have hsum_t : Summable (fun m => f m t) :=
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => hf_le m t (hsub ht)) hu).of_norm
      have hconj : HasSum (fun m => starRingEnd ℂ (f m t)) (starRingEnd ℂ (∑' m, f m t)) :=
        hsum_t.hasSum.map (starRingEnd ℂ) Complex.continuous_conj
      exact hconj.mul_left (ψ t)
  exact hhs.tendsto_sum_nat

/-- Unified theorem: under uniform M-test bounds on `[c, d]` with `c ≤ 0 ≤ d`, the Chen series
    are continuous on `[c, d]` and satisfy both Carathéodory integral equations on `[c, d]`. -/
private lemma chen_integral_eqs_of_uniform_bounds
    {ψ : ℝ → ℂ} {c d : ℝ} (hc : c ≤ 0) (hd : 0 ≤ d)
    (hψ : IntegrableOn ψ (Set.Icc c d) volume)
    (uI uJ : ℕ → ℝ)
    (huI : Summable uI) (huJ : Summable uJ)
    (hI_cont : ∀ m, ContinuousOn (chenI ψ m) (Set.Icc c d))
    (hJ_cont : ∀ m, ContinuousOn (chenJ ψ m) (Set.Icc c d))
    (hI_le : ∀ m, ∀ s ∈ Set.Icc c d, ‖chenI ψ m s‖ ≤ uI m)
    (hJ_le : ∀ m, ∀ s ∈ Set.Icc c d, ‖chenJ ψ m s‖ ≤ uJ m) :
    ContinuousOn (fun s => ∑' m, chenI ψ m s) (Set.Icc c d) ∧
    ContinuousOn (fun s => ∑' m, chenJ ψ m s) (Set.Icc c d) ∧
    (∀ s ∈ Set.Icc c d,
      (∑' m, chenI ψ m s) =
        1 - (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (∑' m, chenJ ψ m t)) ∧
    (∀ s ∈ Set.Icc c d,
      (∑' m, chenJ ψ m s) =
        (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (∑' m, chenI ψ m t)) := by
  refine ⟨continuousOn_tsum hI_cont huI hI_le,
    continuousOn_tsum hJ_cont huJ hJ_le, ?_, ?_⟩
  · intro s hs
    have hsumI : Summable (fun m => chenI ψ m s) :=
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => hI_le m s hs) huI).of_norm
    have hlim_lhs :
        Filter.Tendsto (fun N => ∑ m ∈ Finset.range (N + 1), chenI ψ m s)
          Filter.atTop (nhds (∑' m, chenI ψ m s)) :=
      (hsumI.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
    have hlim_int :=
      tendsto_integral_psi_conj_partial_sum hc hd hψ huJ hJ_cont hJ_le hs
    have hlim_rhs :
        Filter.Tendsto
          (fun N =>
            1 - (1 / 2 : ℂ) *
              ∑ m ∈ Finset.range N, ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (chenJ ψ m t))
          Filter.atTop
          (nhds (1 - (1 / 2 : ℂ) *
            ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (∑' m, chenJ ψ m t))) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hlim_int)
    have hEq :
        (fun N => ∑ m ∈ Finset.range (N + 1), chenI ψ m s) =
        (fun N =>
          1 - (1 / 2 : ℂ) *
            ∑ m ∈ Finset.range N, ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (chenJ ψ m t)) := by
      ext N
      rw [Finset.sum_range_succ']
      have h0 : chenI ψ 0 s = 1 := rfl
      rw [h0, add_comm, sub_eq_add_neg, ← neg_mul, Finset.mul_sum]
      congr 1
    rw [hEq] at hlim_lhs
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  · intro s hs
    have hsumJ : Summable (fun m => chenJ ψ m s) :=
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => hJ_le m s hs) huJ).of_norm
    have hlim_lhs :
        Filter.Tendsto (fun N => ∑ m ∈ Finset.range N, chenJ ψ m s)
          Filter.atTop (nhds (∑' m, chenJ ψ m s)) :=
      hsumJ.hasSum.tendsto_sum_nat
    have hlim_int :=
      tendsto_integral_psi_conj_partial_sum hc hd hψ huI hI_cont hI_le hs
    have hlim_rhs :
        Filter.Tendsto
          (fun N =>
            (1 / 2 : ℂ) *
              ∑ m ∈ Finset.range N, ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (chenI ψ m t))
          Filter.atTop
          (nhds ((1 / 2 : ℂ) *
            ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (∑' m, chenI ψ m t))) :=
      tendsto_const_nhds.mul hlim_int
    have hEq :
        (fun N => ∑ m ∈ Finset.range N, chenJ ψ m s) =
        (fun N =>
          (1 / 2 : ℂ) *
            ∑ m ∈ Finset.range N, ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (chenI ψ m t)) := by
      ext N
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      exact chenJ_eq_integral ψ m s
    rw [hEq] at hlim_lhs
    exact tendsto_nhds_unique hlim_lhs hlim_rhs

-- ============================================================================
-- 3. Pure L¹ Fubini Integration by Parts (ℝ and ℂ) & Carathéodory Solution
-- ============================================================================

/-- Pure `L¹` Fubini proof that any Carathéodory spinor solution preserves `|a|² + |b|² = 1`. -/
private lemma caratheodory_isSU2 {L : ℝ} {ψ a b : ℝ → ℂ} (hL : 0 < L)
    (hψ : IntegrableOn ψ (Set.Icc 0 L) volume)
    (ha_cont : ContinuousOn a (Set.Icc 0 L))
    (hb_cont : ContinuousOn b (Set.Icc 0 L))
    (ha_int : ∀ s ∈ Set.Icc 0 L,
      a s = 1 - (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (b t))
    (hb_int : ∀ s ∈ Set.Icc 0 L,
      b s = (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (a t))
    {s : ℝ} (hs : s ∈ Set.Icc 0 L) :
    IsSU2 (su2Matrix (a s) (b s)) := by
  let f : ℝ → ℂ := fun t => -(1 / 2 : ℂ) * (ψ t * starRingEnd ℂ (b t))
  let g : ℝ → ℂ := fun t => (1 / 2 : ℂ) * (ψ t * starRingEnd ℂ (a t))
  have hf_On : IntegrableOn f (Set.Icc 0 L) volume :=
    (hψ.mul_continuousOn (Complex.continuous_conj.comp_continuousOn hb_cont) isCompact_Icc).const_mul _
  have hg_On : IntegrableOn g (Set.Icc 0 L) volume :=
    (hψ.mul_continuousOn (Complex.continuous_conj.comp_continuousOn ha_cont) isCompact_Icc).const_mul _
  have hf_conj_On : IntegrableOn (fun t => starRingEnd ℂ (f t)) (Set.Icc 0 L) volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hf_On
  have hg_conj_On : IntegrableOn (fun t => starRingEnd ℂ (g t)) (Set.Icc 0 L) volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hg_On
  have hsub : Set.Ioc (0 : ℝ) s ⊆ Set.Icc 0 L :=
    fun t ht => ⟨le_of_lt ht.1, le_trans ht.2 hs.2⟩
  have h0 : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_refl 0, le_of_lt hL⟩
  have hIf : ∀ t ∈ Set.Icc 0 L, (∫ u in (0 : ℝ)..t, f u) = a t - 1 := by
    intro t ht
    rw [intervalIntegral.integral_const_mul, ha_int t ht]
    ring
  have hIg : ∀ t ∈ Set.Icc 0 L, (∫ u in (0 : ℝ)..t, g u) = b t := by
    intro t ht
    rw [intervalIntegral.integral_const_mul, hb_int t ht]
  have hIf_conj : ∀ t ∈ Set.Icc 0 L,
      (∫ u in (0 : ℝ)..t, starRingEnd ℂ (f u)) = starRingEnd ℂ (a t) - 1 := by
    intro t ht
    have hcomm := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
      ((hf_On.mono_set (Set.uIcc_subset_Icc h0 ht)).intervalIntegrable)
    change (∫ u in (0 : ℝ)..t, (Complex.conjCLE.toContinuousLinearMap) (f u)) = _
    rw [hcomm]
    change starRingEnd ℂ (∫ u in (0 : ℝ)..t, f u) = _
    rw [hIf t ht, map_sub, map_one]
  have hIg_conj : ∀ t ∈ Set.Icc 0 L,
      (∫ u in (0 : ℝ)..t, starRingEnd ℂ (g u)) = starRingEnd ℂ (b t) := by
    intro t ht
    have hcomm := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
      ((hg_On.mono_set (Set.uIcc_subset_Icc h0 ht)).intervalIntegrable)
    change (∫ u in (0 : ℝ)..t, (Complex.conjCLE.toContinuousLinearMap) (g u)) = _
    rw [hcomm]
    change starRingEnd ℂ (∫ u in (0 : ℝ)..t, g u) = _
    rw [hIg t ht]
  have hibp_a := l1_integration_by_parts hs.1 (hf_On.mono_set hsub) (hf_conj_On.mono_set hsub)
  have hibp_b := l1_integration_by_parts hs.1 (hg_On.mono_set hsub) (hg_conj_On.mono_set hsub)
  have hfa_int : IntervalIntegrable (fun t => f t * starRingEnd ℂ (a t)) volume 0 s :=
    ((hf_On.mul_continuousOn (Complex.continuous_conj.comp_continuousOn ha_cont) isCompact_Icc).mono_set (Set.uIcc_subset_Icc h0 hs)).intervalIntegrable
  have haf_int : IntervalIntegrable (fun t => a t * starRingEnd ℂ (f t)) volume 0 s :=
    (((by simpa only [mul_comm] using hf_conj_On.mul_continuousOn ha_cont isCompact_Icc : IntegrableOn _ _ _).mono_set (Set.uIcc_subset_Icc h0 hs)).intervalIntegrable)
  have hgb_int : IntervalIntegrable (fun t => g t * starRingEnd ℂ (b t)) volume 0 s :=
    ((hg_On.mul_continuousOn (Complex.continuous_conj.comp_continuousOn hb_cont) isCompact_Icc).mono_set (Set.uIcc_subset_Icc h0 hs)).intervalIntegrable
  have hbg_int : IntervalIntegrable (fun t => b t * starRingEnd ℂ (g t)) volume 0 s :=
    (((by simpa only [mul_comm] using hg_conj_On.mul_continuousOn hb_cont isCompact_Icc : IntegrableOn _ _ _).mono_set (Set.uIcc_subset_Icc h0 hs)).intervalIntegrable)
  have hf_ii : IntervalIntegrable f volume 0 s :=
    (hf_On.mono_set (Set.uIcc_subset_Icc h0 hs)).intervalIntegrable
  have hf_conj_ii : IntervalIntegrable (fun t => starRingEnd ℂ (f t)) volume 0 s :=
    (hf_conj_On.mono_set (Set.uIcc_subset_Icc h0 hs)).intervalIntegrable
  have h1a : (∫ t in (0 : ℝ)..s, f t * (∫ u in (0 : ℝ)..t, starRingEnd ℂ (f u))) =
      (∫ t in (0 : ℝ)..s, f t * starRingEnd ℂ (a t)) - (a s - 1) := by
    have hcongr : (∫ t in (0 : ℝ)..s, f t * (∫ u in (0 : ℝ)..t, starRingEnd ℂ (f u))) =
        ∫ t in (0 : ℝ)..s, (f t * starRingEnd ℂ (a t) - f t) := by
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [Set.uIcc_of_le hs.1] at ht
      rw [hIf_conj t ⟨ht.1, le_trans ht.2 hs.2⟩]
      ring
    rw [hcongr, intervalIntegral.integral_sub hfa_int hf_ii, hIf s hs]
  have h2a : (∫ t in (0 : ℝ)..s, (∫ u in (0 : ℝ)..t, f u) * starRingEnd ℂ (f t)) =
      (∫ t in (0 : ℝ)..s, a t * starRingEnd ℂ (f t)) - (starRingEnd ℂ (a s) - 1) := by
    have hcongr : (∫ t in (0 : ℝ)..s, (∫ u in (0 : ℝ)..t, f u) * starRingEnd ℂ (f t)) =
        ∫ t in (0 : ℝ)..s, (a t * starRingEnd ℂ (f t) - starRingEnd ℂ (f t)) := by
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [Set.uIcc_of_le hs.1] at ht
      rw [hIf t ⟨ht.1, le_trans ht.2 hs.2⟩]
      ring
    rw [hcongr, intervalIntegral.integral_sub haf_int hf_conj_ii, hIf_conj s hs]
  have h1b : (∫ t in (0 : ℝ)..s, g t * (∫ u in (0 : ℝ)..t, starRingEnd ℂ (g u))) =
      ∫ t in (0 : ℝ)..s, g t * starRingEnd ℂ (b t) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le hs.1] at ht
    rw [hIg_conj t ⟨ht.1, le_trans ht.2 hs.2⟩]
  have h2b : (∫ t in (0 : ℝ)..s, (∫ u in (0 : ℝ)..t, g u) * starRingEnd ℂ (g t)) =
      ∫ t in (0 : ℝ)..s, b t * starRingEnd ℂ (g t) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le hs.1] at ht
    rw [hIg t ⟨ht.1, le_trans ht.2 hs.2⟩]
  rw [h1a, h2a, hIf s hs, hIf_conj s hs] at hibp_a
  rw [h1b, h2b, hIg s hs, hIg_conj s hs] at hibp_b
  have hsum_zero :
      (∫ t in (0 : ℝ)..s, f t * starRingEnd ℂ (a t)) +
      (∫ t in (0 : ℝ)..s, a t * starRingEnd ℂ (f t)) +
      (∫ t in (0 : ℝ)..s, g t * starRingEnd ℂ (b t)) +
      (∫ t in (0 : ℝ)..s, b t * starRingEnd ℂ (g t)) = 0 := by
    rw [← intervalIntegral.integral_add hfa_int haf_int,
        ← intervalIntegral.integral_add (hfa_int.add haf_int) hgb_int,
        ← intervalIntegral.integral_add ((hfa_int.add haf_int).add hgb_int) hbg_int]
    have hpt : (fun t =>
        f t * starRingEnd ℂ (a t) + a t * starRingEnd ℂ (f t) +
        g t * starRingEnd ℂ (b t) + b t * starRingEnd ℂ (g t)) = fun _ => (0 : ℂ) := by
      ext t
      simp only [f, g, map_mul, map_neg, map_div₀, map_one, map_ofNat, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
      ring
    rw [hpt, intervalIntegral.integral_zero]
  refine isSU2_su2Matrix_of_mul_conj_add ?_
  linear_combination hsum_zero - hibp_a - hibp_b

-- ============================================================================
-- 4. Continuous ψ : ℝ → ℂ ⇒ Classical Spinor Solution on All of ℝ
-- ============================================================================

private lemma integral_abs_pow_div_factorial (n : ℕ) {c : ℝ} {s : ℝ} :
    (∫ t in (0 : ℝ)..|s|, c * (c * t) ^ n / (Nat.factorial n : ℝ)) =
      (c * |s|) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
  have hEq : (fun t : ℝ => c * (c * t) ^ n / (Nat.factorial n : ℝ)) =
      fun t : ℝ => (c ^ (n + 1) / (Nat.factorial n : ℝ)) * t ^ n := by
    ext t
    rw [mul_pow, pow_succ']
    ring
  rw [hEq, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
  have hfac : (Nat.factorial (n + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac, mul_pow]
  have hne1 : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  have hne2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp [hne1, hne2]
  left
  ring

private lemma norm_integral_le_of_abs_bound_on {f : ℝ → ℂ} {g : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (Set.Icc (-R) R)) (hg : Continuous g)
    (hbound : ∀ t ∈ Set.Icc (-R) R, ‖f t‖ ≤ g |t|) {s : ℝ} (hs : s ∈ Set.Icc (-R) R) :
    ‖∫ t in (0 : ℝ)..s, f t‖ ≤ ∫ u in (0 : ℝ)..|s|, g u := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, by linarith⟩
  have hf_ii : IntervalIntegrable (fun t => ‖f t‖) volume 0 s :=
    (hf.norm.integrableOn_Icc.mono_set (Set.uIcc_subset_Icc h0 hs)).intervalIntegrable
  rcases le_total 0 s with hs0 | hs0
  · rw [abs_of_nonneg hs0]
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := f) hs0
    refine le_trans h1 ?_
    refine intervalIntegral.integral_mono_on hs0 hf_ii (hg.intervalIntegrable 0 s) (fun t ht => ?_)
    have ht_Icc : t ∈ Set.Icc (-R) R := ⟨by linarith [ht.1, hR], le_trans ht.2 hs.2⟩
    simpa [abs_of_nonneg ht.1] using hbound t ht_Icc
  · rw [abs_of_nonpos hs0, intervalIntegral.integral_symm s 0, norm_neg]
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := f) hs0
    refine le_trans h1 ?_
    have hcomp : (∫ u in (0 : ℝ)..(-s), g u) = ∫ t in s..(0 : ℝ), g (-t) := by
      have h := intervalIntegral.integral_comp_neg (f := g) (a := s) (b := 0)
      simp only [neg_zero] at h
      exact h.symm
    rw [hcomp]
    refine intervalIntegral.integral_mono_on hs0 hf_ii.symm
      ((hg.comp continuous_neg).intervalIntegrable s 0) (fun t ht => ?_)
    have ht_Icc : t ∈ Set.Icc (-R) R := ⟨le_trans hs.1 ht.1, by linarith [ht.2, hR]⟩
    simpa [abs_of_nonpos ht.2] using hbound t ht_Icc

private lemma chen_continuous_and_bound_compact {ψ : ℝ → ℂ} (hψ : Continuous ψ)
    {R M : ℝ} (hR : 0 < R) (hM_nn : 0 ≤ M) (hM : ∀ t ∈ Set.Icc (-R) R, ‖ψ t‖ ≤ M) :
    ∀ m : ℕ,
      ContinuousOn (chenI ψ m) (Set.Icc (-R) R) ∧
      (∀ s ∈ Set.Icc (-R) R,
        ‖chenI ψ m s‖ ≤ ((M / 2) * |s|) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) ∧
      ContinuousOn (chenJ ψ m) (Set.Icc (-R) R) ∧
      (∀ s ∈ Set.Icc (-R) R,
        ‖chenJ ψ m s‖ ≤ ((M / 2) * |s|) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ))
  | 0 => by
      have hI0_eq : chenI ψ 0 = fun _ => (1 : ℂ) := rfl
      have hJ0_eq : chenJ ψ 0 = fun s => (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t := rfl
      have hψ_int : IntegrableOn ψ (Set.uIcc (-R) R) volume := by
        rw [Set.uIcc_of_le (by linarith)]
        exact hψ.continuousOn.integrableOn_Icc
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hI0_eq]; exact continuousOn_const
      · intro s _; rw [hI0_eq]; simp
      · rw [hJ0_eq]
        have hprim := intervalIntegral.continuousOn_primitive_interval hψ_int
        rw [Set.uIcc_of_le (by linarith)] at hprim
        have hprim0 : ContinuousOn (fun s => ∫ t in (0 : ℝ)..s, ψ t) (Set.Icc (-R) R) := by
          have hsub : ∀ s ∈ Set.Icc (-R) R,
              (∫ t in (0 : ℝ)..s, ψ t) =
                (∫ t in (-R)..s, ψ t) - (∫ t in (-R)..(0 : ℝ), ψ t) := by
            intro s hs
            have h1 := hψ.intervalIntegrable (μ := volume) (-R) 0
            have h2 := hψ.intervalIntegrable (μ := volume) 0 s
            exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h1 h2)
          refine (hprim.sub continuousOn_const).congr (fun s hs => hsub s hs)
        exact continuousOn_const.mul hprim0
      · intro s hs
        rw [hJ0_eq]
        rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
        have hle := norm_integral_le_of_abs_bound_on hR hψ.continuousOn continuous_const hM hs
        have hint_c : (∫ _ in (0 : ℝ)..|s|, M) = |s| * M := by simp
        rw [hint_c] at hle
        simp only [mul_zero, zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
        linarith
  | m + 1 => by
      obtain ⟨_, _, hJm_cont, hJm_bound⟩ := chen_continuous_and_bound_compact hψ hR hM_nn hM m
      have hI_eq : chenI ψ (m + 1) = fun s =>
          -(1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (chenJ ψ m t) := rfl
      have hJ_eq : chenJ ψ (m + 1) = fun s =>
          (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (chenI ψ (m + 1) t) := rfl
      have hfI_cont : ContinuousOn (fun t => ψ t * starRingEnd ℂ (chenJ ψ m t)) (Set.Icc (-R) R) :=
        hψ.continuousOn.mul (Complex.continuous_conj.comp_continuousOn hJm_cont)
      have hfI_int : IntegrableOn (fun t => ψ t * starRingEnd ℂ (chenJ ψ m t)) (Set.Icc (-R) R) volume :=
        hfI_cont.integrableOn_Icc
      have h0 : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, by linarith⟩
      have hI_cont : ContinuousOn (chenI ψ (m + 1)) (Set.Icc (-R) R) := by
        rw [hI_eq]
        have hint : IntegrableOn (fun t => ψ t * starRingEnd ℂ (chenJ ψ m t))
            (Set.uIcc (-R) R) volume := by
          rw [Set.uIcc_of_le (by linarith)]; exact hfI_int
        have hprim := intervalIntegral.continuousOn_primitive_interval hint
        rw [Set.uIcc_of_le (by linarith)] at hprim
        have hprim0 : ContinuousOn (fun s => ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (chenJ ψ m t))
            (Set.Icc (-R) R) := by
          refine (hprim.sub (continuousOn_const (c := ∫ t in (-R)..(0 : ℝ), ψ t * starRingEnd ℂ (chenJ ψ m t)))).congr (fun s hs => ?_)
          have h1 := (hfI_int.mono_set (Set.uIcc_subset_Icc ⟨le_refl _, by linarith⟩ h0)).intervalIntegrable
          have h2 := (hfI_int.mono_set (Set.uIcc_subset_Icc h0 hs)).intervalIntegrable
          exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h1 h2)
        exact continuousOn_const.mul hprim0
      have hI_bound : ∀ s ∈ Set.Icc (-R) R,
          ‖chenI ψ (m + 1) s‖ ≤
            ((M / 2) * |s|) ^ (2 * (m + 1)) / (Nat.factorial (2 * (m + 1)) : ℝ) := by
        intro s hs
        rw [hI_eq]
        rw [norm_mul, show ‖-(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
        have hg_cont : Continuous
            (fun u : ℝ => (M / 2) * ((M / 2) * u) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) := by
          fun_prop
        have hf_scaled_cont : ContinuousOn
            (fun t => (1 / 2 : ℂ) * (ψ t * starRingEnd ℂ (chenJ ψ m t))) (Set.Icc (-R) R) :=
          continuousOn_const.mul hfI_cont
        have hpt : ∀ t ∈ Set.Icc (-R) R,
            ‖(1 / 2 : ℂ) * (ψ t * starRingEnd ℂ (chenJ ψ m t))‖ ≤
              (M / 2) * ((M / 2) * |t|) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ) := by
          intro t ht
          rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, norm_mul, Complex.norm_conj]
          have h1 := hM t ht
          have h2 := hJm_bound t ht
          have hmul : (1 / 2 : ℝ) * (‖ψ t‖ * ‖chenJ ψ m t‖) ≤
              (1 / 2 : ℝ) * (M * (((M / 2) * |t|) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ))) := by
            gcongr
          linarith [show (1 / 2 : ℝ) * (M * (((M / 2) * |t|) ^ (2 * m + 1) /
              (Nat.factorial (2 * m + 1) : ℝ))) =
              (M / 2) * ((M / 2) * |t|) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ) by ring]
        have hstep := norm_integral_le_of_abs_bound_on hR hf_scaled_cont hg_cont hpt hs
        rw [intervalIntegral.integral_const_mul, norm_mul] at hstep
        rw [show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at hstep
        have heval := integral_abs_pow_div_factorial (2 * m + 1) (c := M / 2) (s := s)
        calc
          (1 / 2 : ℝ) * ‖∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (chenJ ψ m t)‖
              ≤ ∫ u in (0 : ℝ)..|s|,
                  (M / 2) * ((M / 2) * u) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ) := hstep
          _ = ((M / 2) * |s|) ^ (2 * m + 2) / (Nat.factorial (2 * m + 2) : ℝ) := heval
          _ = ((M / 2) * |s|) ^ (2 * (m + 1)) / (Nat.factorial (2 * (m + 1)) : ℝ) := by ring_nf
      have hfJ_cont : ContinuousOn (fun t => ψ t * starRingEnd ℂ (chenI ψ (m + 1) t)) (Set.Icc (-R) R) :=
        hψ.continuousOn.mul (Complex.continuous_conj.comp_continuousOn hI_cont)
      have hfJ_int : IntegrableOn (fun t => ψ t * starRingEnd ℂ (chenI ψ (m + 1) t)) (Set.Icc (-R) R) volume :=
        hfJ_cont.integrableOn_Icc
      have hJ_cont : ContinuousOn (chenJ ψ (m + 1)) (Set.Icc (-R) R) := by
        rw [hJ_eq]
        have hint : IntegrableOn (fun t => ψ t * starRingEnd ℂ (chenI ψ (m + 1) t))
            (Set.uIcc (-R) R) volume := by
          rw [Set.uIcc_of_le (by linarith)]; exact hfJ_int
        have hprim := intervalIntegral.continuousOn_primitive_interval hint
        rw [Set.uIcc_of_le (by linarith)] at hprim
        have hprim0 : ContinuousOn (fun s => ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (chenI ψ (m + 1) t))
            (Set.Icc (-R) R) := by
          refine (hprim.sub (continuousOn_const (c := ∫ t in (-R)..(0 : ℝ), ψ t * starRingEnd ℂ (chenI ψ (m + 1) t)))).congr (fun s hs => ?_)
          have h1 := (hfJ_int.mono_set (Set.uIcc_subset_Icc ⟨le_refl _, by linarith⟩ h0)).intervalIntegrable
          have h2 := (hfJ_int.mono_set (Set.uIcc_subset_Icc h0 hs)).intervalIntegrable
          exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h1 h2)
        exact continuousOn_const.mul hprim0
      have hJ_bound : ∀ s ∈ Set.Icc (-R) R,
          ‖chenJ ψ (m + 1) s‖ ≤
            ((M / 2) * |s|) ^ (2 * (m + 1) + 1) / (Nat.factorial (2 * (m + 1) + 1) : ℝ) := by
        intro s hs
        rw [hJ_eq]
        rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
        have hg_cont : Continuous
            (fun u : ℝ => (M / 2) * ((M / 2) * u) ^ (2 * (m + 1)) / (Nat.factorial (2 * (m + 1)) : ℝ)) := by
          fun_prop
        have hf_scaled_cont : ContinuousOn
            (fun t => (1 / 2 : ℂ) * (ψ t * starRingEnd ℂ (chenI ψ (m + 1) t))) (Set.Icc (-R) R) :=
          continuousOn_const.mul hfJ_cont
        have hpt : ∀ t ∈ Set.Icc (-R) R,
            ‖(1 / 2 : ℂ) * (ψ t * starRingEnd ℂ (chenI ψ (m + 1) t))‖ ≤
              (M / 2) * ((M / 2) * |t|) ^ (2 * (m + 1)) / (Nat.factorial (2 * (m + 1)) : ℝ) := by
          intro t ht
          rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, norm_mul, Complex.norm_conj]
          have h1 := hM t ht
          have h2 := hI_bound t ht
          have hmul : (1 / 2 : ℝ) * (‖ψ t‖ * ‖chenI ψ (m + 1) t‖) ≤
              (1 / 2 : ℝ) * (M * (((M / 2) * |t|) ^ (2 * (m + 1)) / (Nat.factorial (2 * (m + 1)) : ℝ))) := by
            gcongr
          linarith [show (1 / 2 : ℝ) * (M * (((M / 2) * |t|) ^ (2 * (m + 1)) /
              (Nat.factorial (2 * (m + 1)) : ℝ))) =
              (M / 2) * ((M / 2) * |t|) ^ (2 * (m + 1)) / (Nat.factorial (2 * (m + 1)) : ℝ) by ring]
        have hstep := norm_integral_le_of_abs_bound_on hR hf_scaled_cont hg_cont hpt hs
        rw [intervalIntegral.integral_const_mul, norm_mul] at hstep
        rw [show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at hstep
        have heval := integral_abs_pow_div_factorial (2 * (m + 1)) (c := M / 2) (s := s)
        exact le_trans hstep (le_of_eq heval)
      exact ⟨hI_cont, hI_bound, hJ_cont, hJ_bound⟩

private lemma chen_continuous_integral_eqs_on_R {ψ : ℝ → ℂ} (hψ : Continuous ψ) :
    Continuous (fun s => ∑' m, chenI ψ m s) ∧
    Continuous (fun s => ∑' m, chenJ ψ m s) ∧
    (∀ s : ℝ,
      (∑' m, chenI ψ m s) =
        1 - (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (∑' m, chenJ ψ m t)) ∧
    (∀ s : ℝ,
      (∑' m, chenJ ψ m s) =
        (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (∑' m, chenI ψ m t)) := by
  have hlocal : ∀ R : ℝ, 0 < R →
      ContinuousOn (fun s => ∑' m, chenI ψ m s) (Set.Icc (-R) R) ∧
      ContinuousOn (fun s => ∑' m, chenJ ψ m s) (Set.Icc (-R) R) ∧
      (∀ s ∈ Set.Icc (-R) R,
        (∑' m, chenI ψ m s) =
          1 - (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (∑' m, chenJ ψ m t)) ∧
      (∀ s ∈ Set.Icc (-R) R,
        (∑' m, chenJ ψ m s) =
          (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (∑' m, chenI ψ m t)) := by
    intro R hR
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hψ.continuousOn (s := Set.Icc (-R) R))
    set M := max M₀ 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    have hM : ∀ t ∈ Set.Icc (-R) R, ‖ψ t‖ ≤ M := fun t ht => le_trans (hM₀ t ht) (le_max_left _ _)
    set K := (M / 2) * R
    have hK_nn : 0 ≤ K := by positivity
    have hExp := Real.summable_pow_div_factorial K
    have huI : Summable (fun m => K ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) :=
      hExp.comp_injective (fun _ _ h => by omega)
    have huJ : Summable (fun m => K ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) :=
      hExp.comp_injective (fun _ _ h => by omega)
    refine chen_integral_eqs_of_uniform_bounds (c := -R) (d := R)
      (by linarith) (by linarith) hψ.continuousOn.integrableOn_Icc
      (fun m => K ^ (2 * m) / (Nat.factorial (2 * m) : ℝ))
      (fun m => K ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ))
      huI huJ
      (fun m => (chen_continuous_and_bound_compact hψ hR hM_nn hM m).1)
      (fun m => (chen_continuous_and_bound_compact hψ hR hM_nn hM m).2.2.1)
      (fun m s hs => ?_) (fun m s hs => ?_)
    · have h1 := (chen_continuous_and_bound_compact hψ hR hM_nn hM m).2.1 s hs
      have habs : |s| ≤ R := abs_le.mpr hs
      have hle : (M / 2) * |s| ≤ K := mul_le_mul_of_nonneg_left habs (by linarith)
      exact le_trans h1
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle _) (by positivity))
    · have h1 := (chen_continuous_and_bound_compact hψ hR hM_nn hM m).2.2.2 s hs
      have habs : |s| ≤ R := abs_le.mpr hs
      have hle : (M / 2) * |s| ≤ K := mul_le_mul_of_nonneg_left habs (by linarith)
      exact le_trans h1
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle _) (by positivity))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro s
    have hR : 0 < |s| + 1 := by positivity
    have hmem : Set.Icc (-(|s| + 1)) (|s| + 1) ∈ nhds s :=
      Icc_mem_nhds (by linarith [neg_abs_le s]) (by linarith [le_abs_self s])
    exact (hlocal (|s| + 1) hR).1.continuousAt hmem
  · rw [continuous_iff_continuousAt]
    intro s
    have hR : 0 < |s| + 1 := by positivity
    have hmem : Set.Icc (-(|s| + 1)) (|s| + 1) ∈ nhds s :=
      Icc_mem_nhds (by linarith [neg_abs_le s]) (by linarith [le_abs_self s])
    exact (hlocal (|s| + 1) hR).2.1.continuousAt hmem
  · intro s
    have hR : 0 < |s| + 1 := by positivity
    have hs : s ∈ Set.Icc (-(|s| + 1)) (|s| + 1) :=
      ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
    exact (hlocal (|s| + 1) hR).2.2.1 s hs
  · intro s
    have hR : 0 < |s| + 1 := by positivity
    have hs : s ∈ Set.Icc (-(|s| + 1)) (|s| + 1) :=
      ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
    exact (hlocal (|s| + 1) hR).2.2.2 s hs

/-- Unified classical theorem: for every continuous `ψ : ℝ → ℂ`, the Chen series `(a, b)` is a
    global classical `IsSpinorSolution ψ a b` on all of `ℝ`. -/
private lemma chen_isSpinorSolution_of_continuous {ψ : ℝ → ℂ} (hψ : Continuous ψ) :
    IsSpinorSolution ψ
      (fun s => ∑' m, chenI ψ m s)
      (fun s => ∑' m, chenJ ψ m s) := by
  set a : ℝ → ℂ := fun s => ∑' m, chenI ψ m s
  set b : ℝ → ℂ := fun s => ∑' m, chenJ ψ m s
  obtain ⟨ha_cont, hb_cont, ha_int, hb_int⟩ := chen_continuous_integral_eqs_on_R hψ
  have ha0 : a 0 = 1 := tsum_chenI_zero ψ
  have hb0 : b 0 = 0 := tsum_chenJ_zero ψ
  have ha_deriv : ∀ s, HasDerivAt a (-(1 / 2 : ℂ) * ψ s * starRingEnd ℂ (b s)) s := by
    intro s
    have hf_cont : Continuous (fun t => ψ t * starRingEnd ℂ (b t)) :=
      hψ.mul (Complex.continuous_conj.comp hb_cont)
    have hftc : HasDerivAt (fun u => ∫ t in (0 : ℝ)..u, ψ t * starRingEnd ℂ (b t))
        (ψ s * starRingEnd ℂ (b s)) s :=
      intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 s)
        (hf_cont.stronglyMeasurableAtFilter volume (nhds s)) hf_cont.continuousAt
    have h1 := (hftc.const_mul (1 / 2 : ℂ)).const_sub (1 : ℂ)
    have hEq : (fun u => 1 - (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..u, ψ t * starRingEnd ℂ (b t)) = a := by
      ext u; exact (ha_int u).symm
    rw [hEq] at h1
    convert h1 using 1
    ring
  have hb_deriv : ∀ s, HasDerivAt b ((1 / 2 : ℂ) * ψ s * starRingEnd ℂ (a s)) s := by
    intro s
    have hf_cont : Continuous (fun t => ψ t * starRingEnd ℂ (a t)) :=
      hψ.mul (Complex.continuous_conj.comp ha_cont)
    have hftc : HasDerivAt (fun u => ∫ t in (0 : ℝ)..u, ψ t * starRingEnd ℂ (a t))
        (ψ s * starRingEnd ℂ (a s)) s :=
      intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 s)
        (hf_cont.stronglyMeasurableAtFilter volume (nhds s)) hf_cont.continuousAt
    have h1 := hftc.const_mul (1 / 2 : ℂ)
    have hEq : (fun u => (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..u, ψ t * starRingEnd ℂ (a t)) = b := by
      ext u; exact (hb_int u).symm
    rw [hEq] at h1
    convert h1 using 1
    ring
  have hsu2 : ∀ s, IsSU2 (su2Matrix (a s) (b s)) := by
    let F : ℝ → ℂ := fun t => a t * starRingEnd ℂ (a t) + b t * starRingEnd ℂ (b t)
    have hF_deriv : ∀ t, HasDerivAt F 0 t := by
      intro t
      have ha_t := ha_deriv t
      have hb_t := hb_deriv t
      have ha_conj_t : HasDerivAt (fun u => starRingEnd ℂ (a u))
          (starRingEnd ℂ (-(1 / 2 : ℂ) * ψ t * starRingEnd ℂ (b t))) t :=
        Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ha_t
      have hb_conj_t : HasDerivAt (fun u => starRingEnd ℂ (b u))
          (starRingEnd ℂ ((1 / 2 : ℂ) * ψ t * starRingEnd ℂ (a t))) t :=
        Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hb_t
      have hF_t := (ha_t.mul ha_conj_t).add (hb_t.mul hb_conj_t)
      convert hF_t using 1
      simp only [map_mul, map_neg, map_div₀, map_one, map_ofNat, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
      ring
    have hF_const : ∀ s, F s = F 0 := fun s =>
      is_const_of_deriv_eq_zero (fun t => (hF_deriv t).differentiableAt)
        (fun t => (hF_deriv t).deriv) s 0
    intro s
    refine isSU2_su2Matrix_of_mul_conj_add ?_
    have hFs := hF_const s
    simp only [F, ha0, hb0, map_one, map_zero, mul_one, mul_zero, add_zero] at hFs
    exact hFs
  exact ⟨ha0, hb0, hsu2, ha_deriv, hb_deriv⟩


/-- **Theorem 3 (Conjunction 6):** For every `L¹([0, L])` Bishop curvature datum `B`, the Chen
    iterated-integral series `(∑' m, chenI B.ψ m, ∑' m, chenJ B.ψ m)` is a Carathéodory solution
    of the `SU(2)` spinor system on `[0, L]`. -/
theorem theorem3_chen_caratheodory (L : ℝ) (B : BishopCurvatureData L) :
    IsSpinorCaratheodorySolution L B.ψ
      (fun s => ∑' m, chenI B.ψ m s)
      (fun s => ∑' m, chenJ B.ψ m s) := by
  set K := chenNormParam B.ψ L
  have hK_nn : 0 ≤ K := by
    have h0 : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_refl 0, le_of_lt B.hL⟩
    exact le_trans (chenCumul_nonneg B h0) (chenCumul_le_param B h0)
  have hExp := Real.summable_pow_div_factorial K
  have huI : Summable (fun m => K ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) :=
    hExp.comp_injective (fun _ _ h => by omega)
  have huJ : Summable (fun m => K ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) :=
    hExp.comp_injective (fun _ _ h => by omega)
  obtain ⟨ha_cont, hb_cont, ha_int, hb_int⟩ :=
    chen_integral_eqs_of_uniform_bounds (c := 0) (d := L)
      (le_refl 0) (le_of_lt B.hL) (integrableOn_psi B)
      (fun m => K ^ (2 * m) / (Nat.factorial (2 * m) : ℝ))
      (fun m => K ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ))
      huI huJ
      (fun m => (chen_continuous_and_bound B m).1)
      (fun m => (chen_continuous_and_bound B m).2.2.1)
      (fun m s hs => by
        have h1 := (chen_continuous_and_bound B m).2.1 s hs
        exact le_trans h1 (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (chenCumul_nonneg B hs) (chenCumul_le_param B hs) _) (by positivity)))
      (fun m s hs => by
        have h1 := (chen_continuous_and_bound B m).2.2.2 s hs
        exact le_trans h1 (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (chenCumul_nonneg B hs) (chenCumul_le_param B hs) _) (by positivity)))
  refine ⟨tsum_chenI_zero B.ψ, tsum_chenJ_zero B.ψ, ha_cont, hb_cont, ?_, ha_int, hb_int⟩
  intro s hs
  exact caratheodory_isSU2 B.hL (integrableOn_psi B) ha_cont hb_cont ha_int hb_int hs

/-- **Theorem 3 (Conjunction 7):** For every smooth `CurvatureTorsionData L`, the Chen series
    for `complexBishopCurvature D` is a classical `IsSpinorSolution` on all of `ℝ`. -/
theorem theorem3_chen_classical_frenet (L : ℝ) (D : CurvatureTorsionData L) :
    IsSpinorSolution (complexBishopCurvature D)
      (fun s => ∑' m, chenI (complexBishopCurvature D) m s)
      (fun s => ∑' m, chenJ (complexBishopCurvature D) m s) := by
  have hκ_cont : Continuous D.κ := D.hκ_smooth.continuous
  have hτ_cont : Continuous D.τ := D.hτ_smooth.continuous
  have hphase_cont : Continuous (bishopPhase D.τ) := by
    rw [continuous_iff_continuousAt]
    intro s
    have hR : 0 < |s| + 1 := by positivity
    have hint : IntegrableOn D.τ (Set.uIcc (-(|s| + 1)) (|s| + 1)) volume := by
      rw [Set.uIcc_of_le (by linarith)]
      exact hτ_cont.continuousOn.integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval hint
    rw [Set.uIcc_of_le (by linarith)] at hprim
    have hprim0 : ContinuousOn (bishopPhase D.τ) (Set.Icc (-(|s| + 1)) (|s| + 1)) := by
      refine (hprim.sub (continuousOn_const (c := ∫ t in (-(|s| + 1))..(0 : ℝ), D.τ t))).congr
        (fun t _ => ?_)
      have h1 := hτ_cont.intervalIntegrable (μ := volume) (-(|s| + 1)) 0
      have h2 := hτ_cont.intervalIntegrable (μ := volume) 0 t
      unfold bishopPhase
      exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h1 h2)
    exact hprim0.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le s]) (by linarith [le_abs_self s]))
  have hψ_cont : Continuous (complexBishopCurvature D) := by
    unfold complexBishopCurvature
    exact (Complex.continuous_ofReal.comp hκ_cont).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hphase_cont)))
  exact chen_isSpinorSolution_of_continuous hψ_cont

/-- **Theorem 3 (Conjunction 8):** For every smooth `BishopCurvatureData L`, the Chen series
    for `B.ψ` is a classical `IsSpinorSolution` on all of `ℝ`. -/
theorem theorem3_chen_classical_bishop (L : ℝ) (B : BishopCurvatureData L)
    (hk₁ : ContDiff ℝ (⊤ : ℕ∞) B.k₁) (hk₂ : ContDiff ℝ (⊤ : ℕ∞) B.k₂) :
    IsSpinorSolution B.ψ
      (fun s => ∑' m, chenI B.ψ m s)
      (fun s => ∑' m, chenJ B.ψ m s) := by
  have hψ_cont : Continuous B.ψ := by
    unfold BishopCurvatureData.ψ complexCurvature
    exact (Complex.continuous_ofReal.comp hk₁.continuous).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hk₂.continuous))
  exact chen_isSpinorSolution_of_continuous hψ_cont

end DG26.ProofT3SpinorODE
