import TheoremStatements
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Complete Formal Proof of `Theorem2_MagnusFenchel_Statement` (DG-26)

Proves `DG26.TheoremStatements.Theorem2_MagnusFenchel_Statement` in full against
the immutable sealed `TheoremStatements.lean` (`Statements/`), using Horn's (1971) elementary
1D calculus proof of Fenchel's theorem, with zero `sorry`, zero `admit`,
zero custom `axiom`, zero `grind`, and zero `native_decide`.
-/

namespace DG26.ProofT2Fenchel

open DG26.TheoremStatements
open Matrix MeasureTheory Filter Topology

-- ============================================================================
-- 1. Elementary Euclidean 3D Helpers & Spectral Norm
-- ============================================================================

lemma abs_dotProduct_le_one {u v : Fin 3 → ℝ}
    (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) :
    |dotProduct u v| ≤ 1 := by
  have hsq : (dotProduct u v) ^ 2 ≤ 1 := by
    have h : (dotProduct u v) ^ 2 ≤ dotProduct u u * dotProduct v v := by
      simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    rwa [hu, hv, mul_one] at h
  nlinarith [sq_abs (dotProduct u v), abs_nonneg (dotProduct u v)]

/-- Orthogonal projection bound: if `‖u‖ = 1`, `‖v‖ = 1`, and `⟨w, u⟩ = 0`, then
    `⟨w, v⟩² ≤ ‖w‖² (1 - ⟨u, v⟩²)`. -/
lemma dotProduct_sq_le_orth {u v w : Fin 3 → ℝ}
    (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) (hwu : dotProduct w u = 0) :
    (dotProduct w v) ^ 2 ≤ dotProduct w w * (1 - (dotProduct u v) ^ 2) := by
  let c := dotProduct u v
  let vperp : Fin 3 → ℝ := v - c • u
  have h1 : dotProduct w vperp = dotProduct w v := by
    simp [vperp, dotProduct_sub, dotProduct_smul, hwu]
  have h2 : dotProduct vperp vperp = 1 - c ^ 2 := by
    have hexp : dotProduct vperp vperp =
        dotProduct v v - 2 * c * dotProduct u v + c ^ 2 * dotProduct u u := by
      simp [dotProduct, vperp, Fin.sum_univ_three]; ring
    rw [hexp, hv, hu]; dsimp [c]; ring
  have hcs : (dotProduct w vperp) ^ 2 ≤ dotProduct w w * dotProduct vperp vperp := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w vperp
  rwa [h1, h2] at hcs

private lemma bishopMatrix_spectral_norm_bound (k₁ k₂ : ℝ) (v : Fin 3 → ℝ) :
    (∑ i : Fin 3, ((bishopMatrix k₁ k₂).mulVec v i) ^ 2) ≤
      (k₁ ^ 2 + k₂ ^ 2) * (∑ i : Fin 3, (v i) ^ 2) := by
  have hdiff :
      (k₁ ^ 2 + k₂ ^ 2) * (∑ i : Fin 3, (v i) ^ 2) -
        (∑ i : Fin 3, ((bishopMatrix k₁ k₂).mulVec v i) ^ 2) =
      (k₁ * v 2 - k₂ * v 1) ^ 2 := by
    simp [bishopMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  nlinarith [sq_nonneg (k₁ * v 2 - k₂ * v 1)]

private lemma bishopMatrix_spectral_norm_attained (k₁ k₂ : ℝ) :
    (∑ i : Fin 3, ((bishopMatrix k₁ k₂).mulVec ![1, 0, 0] i) ^ 2) = k₁ ^ 2 + k₂ ^ 2 := by
  simp [bishopMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

-- ============================================================================
-- 2. Calculus & Frame Helpers for a `C²` Bishop Solution
-- ============================================================================

lemma hasDerivAt_matrix_entry {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {M : Matrix (Fin 3) (Fin 3) ℝ} {s : ℝ}
    (h : HasDerivAt F M s) (i j : Fin 3) :
    HasDerivAt (fun t => F t i j) (M i j) s :=
  hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j

private lemma isSO3_col_dot {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsSO3 M) (j k : Fin 3) :
    (∑ i : Fin 3, M i j * M i k) = if j = k then 1 else 0 := by
  have h := congrFun (congrFun hM.1 j) k
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h

-- ============================================================================
-- 3. Spherical Distance Estimate (Regularized 1D FTC + ε → 0⁺)
-- ============================================================================

/-- For a `C¹` unit-speed spherical curve `T : ℝ → S²` with continuous derivative `T'`,
    `⟨T'(t), T(t)⟩ = 0`, and `κ(t) = √(‖T'(t)‖₂²)`, the spherical distance to any unit
    vector `v ∈ S²` satisfies `|arccos ⟨T(b), v⟩ - arccos ⟨T(a), v⟩| ≤ ∫_a^b κ(t) dt`. -/
private lemma spherical_arccos_lip
    {T T' : ℝ → Fin 3 → ℝ} {κ : ℝ → ℝ}
    (hT_unit : ∀ t, dotProduct (T t) (T t) = 1)
    (hT_deriv : ∀ t i, HasDerivAt (fun s => T s i) (T' t i) t)
    (hT'_orth : ∀ t, dotProduct (T' t) (T t) = 0)
    (hT'_cont : ∀ i, Continuous (fun t => T' t i))
    (hκ_eq : ∀ t, κ t = Real.sqrt (dotProduct (T' t) (T' t)))
    (hκ_cont : Continuous κ)
    {v : Fin 3 → ℝ} (hv : dotProduct v v = 1)
    {a b : ℝ} (hab : a ≤ b) :
    |Real.arccos (dotProduct (T b) v) - Real.arccos (dotProduct (T a) v)| ≤ ∫ t in a..b, κ t := by
  have hT_cont : ∀ i, Continuous (fun t => T t i) := fun i =>
    continuous_iff_continuousAt.mpr fun t => (hT_deriv t i).continuousAt
  -- Step 1: Regularized bound for any r ∈ (0, 1).
  have hreg : ∀ r : ℝ, 0 < r → r < 1 →
      |Real.arccos (r * dotProduct (T b) v) - Real.arccos (r * dotProduct (T a) v)| ≤ ∫ t in a..b, κ t := by
    intro r hr0 hr1
    let φ : ℝ → ℝ := fun t => r * dotProduct (T t) v
    let φ' : ℝ → ℝ := fun t => r * dotProduct (T' t) v
    let g : ℝ → ℝ := fun t => Real.arccos (φ t)
    let g' : ℝ → ℝ := fun t => -(Real.sqrt (1 - (φ t) ^ 2))⁻¹ * φ' t
    have hφ_abs : ∀ t, |φ t| ≤ r := by
      intro t
      have hdv : |dotProduct (T t) v| ≤ 1 := abs_dotProduct_le_one (hT_unit t) hv
      dsimp [φ]
      rw [abs_mul, abs_of_pos hr0]
      nlinarith
    have hrad_pos : ∀ t, 0 < 1 - (φ t) ^ 2 := by
      intro t
      have hlt : |φ t| < 1 := lt_of_le_of_lt (hφ_abs t) hr1
      have hsq : (φ t) ^ 2 < 1 := by
        nlinarith [sq_abs (φ t), abs_nonneg (φ t)]
      linarith
    have hφ_deriv : ∀ t, HasDerivAt φ (φ' t) t := by
      intro t
      have hsum : HasDerivAt (fun s => dotProduct (T s) v) (dotProduct (T' t) v) t := by
        simpa [dotProduct] using HasDerivAt.sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
          (hT_deriv t i).mul_const (v i))
      simpa [φ, φ'] using hsum.const_mul r
    have hg_deriv : ∀ t, HasDerivAt g (g' t) t := by
      intro t
      have hlt : |φ t| < 1 := lt_of_le_of_lt (hφ_abs t) hr1
      have hne1 : φ t ≠ 1 := by
        intro heq; rw [heq, abs_one] at hlt; exact lt_irrefl _ hlt
      have hnem1 : φ t ≠ -1 := by
        intro heq; rw [heq, abs_neg, abs_one] at hlt; exact lt_irrefl _ hlt
      simpa [g, g', one_div] using (Real.hasDerivAt_arccos hnem1 hne1).comp t (hφ_deriv t)
    have hφ_cont : Continuous φ := by dsimp [φ, dotProduct]; fun_prop
    have hφ'_cont : Continuous φ' := by dsimp [φ', dotProduct]; fun_prop
    have hg'_cont : Continuous g' := by
      dsimp [g']
      fun_prop (disch := intro t; exact ne_of_gt (Real.sqrt_pos.mpr (hrad_pos t)))
    have hg'_bound : ∀ t, ‖g' t‖ ≤ κ t := by
      intro t
      have hsq_rad : 0 < Real.sqrt (1 - (φ t) ^ 2) := Real.sqrt_pos.mpr (hrad_pos t)
      have hκ_nn : 0 ≤ κ t := by rw [hκ_eq t]; exact Real.sqrt_nonneg _
      have horth : (dotProduct (T' t) v) ^ 2 ≤ dotProduct (T' t) (T' t) * (1 - (dotProduct (T t) v) ^ 2) :=
        dotProduct_sq_le_orth (hT_unit t) hv (hT'_orth t)
      have h1 : (φ' t) ^ 2 ≤ dotProduct (T' t) (T' t) * (1 - (φ t) ^ 2) := by
        have hr_sq : r ^ 2 ≤ 1 := by nlinarith
        have hdot_nn : 0 ≤ dotProduct (T' t) (T' t) := Finset.sum_nonneg (fun i _ => mul_self_nonneg (T' t i))
        have hsub : 1 - (dotProduct (T t) v) ^ 2 ≤ 1 - (φ t) ^ 2 := by
          dsimp [φ]; rw [mul_pow]; grw [hr_sq]; linarith
        have hstep1 : (φ' t) ^ 2 ≤ (dotProduct (T' t) v) ^ 2 := by
          dsimp [φ']; rw [mul_pow]; grw [hr_sq]; linarith
        have hstep2 : dotProduct (T' t) (T' t) * (1 - (dotProduct (T t) v) ^ 2) ≤
            dotProduct (T' t) (T' t) * (1 - (φ t) ^ 2) := by gcongr
        linarith
      have hsq_le : (|φ' t|) ^ 2 ≤ (κ t * Real.sqrt (1 - (φ t) ^ 2)) ^ 2 := by
        rw [sq_abs, hκ_eq t, mul_pow (Real.sqrt _),
          Real.sq_sqrt (show 0 ≤ dotProduct (T' t) (T' t) from Finset.sum_nonneg fun i _ => mul_self_nonneg _),
          Real.sq_sqrt (le_of_lt (hrad_pos t))]
        exact h1
      have habs_le : |φ' t| ≤ κ t * Real.sqrt (1 - (φ t) ^ 2) := by
        nlinarith [abs_nonneg (φ' t), mul_nonneg hκ_nn (le_of_lt hsq_rad)]
      have hnorm : ‖g' t‖ = |φ' t| / Real.sqrt (1 - (φ t) ^ 2) := by
        rw [Real.norm_eq_abs]
        dsimp [g']
        rw [abs_mul, abs_neg, abs_inv, abs_of_pos hsq_rad, div_eq_inv_mul]
      rw [hnorm, div_le_iff₀ hsq_rad]
      exact habs_le
    have hftc : ∫ t in a..b, g' t = g b - g a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hg_deriv t) (hg'_cont.intervalIntegrable a b)
    have hnorm_int : ‖∫ t in a..b, g' t‖ ≤ ∫ t in a..b, κ t :=
      intervalIntegral.norm_integral_le_of_norm_le hab
        (Filter.Eventually.of_forall fun t _ => hg'_bound t)
        (hκ_cont.intervalIntegrable a b)
    rw [hftc, Real.norm_eq_abs] at hnorm_int
    exact hnorm_int
  -- Step 2: Take r_n = 1 - 1 / (n + 2) → 1⁻ by continuity of `Real.arccos`.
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
      (fun n : ℕ => |Real.arccos (rn n * dotProduct (T b) v) - Real.arccos (rn n * dotProduct (T a) v)|)
      atTop
      (nhds |Real.arccos (dotProduct (T b) v) - Real.arccos (dotProduct (T a) v)|) := by
    have hb : Tendsto (fun n : ℕ => Real.arccos (rn n * dotProduct (T b) v))
        atTop (nhds (Real.arccos (dotProduct (T b) v))) := by
      have hm : Tendsto (fun n : ℕ => rn n * dotProduct (T b) v) atTop (nhds (1 * dotProduct (T b) v)) :=
        hrn_tendsto.mul tendsto_const_nhds
      rw [one_mul] at hm
      exact (Real.continuous_arccos.tendsto _).comp hm
    have ha : Tendsto (fun n : ℕ => Real.arccos (rn n * dotProduct (T a) v))
        atTop (nhds (Real.arccos (dotProduct (T a) v))) := by
      have hm : Tendsto (fun n : ℕ => rn n * dotProduct (T a) v) atTop (nhds (1 * dotProduct (T a) v)) :=
        hrn_tendsto.mul tendsto_const_nhds
      rw [one_mul] at hm
      exact (Real.continuous_arccos.tendsto _).comp hm
    exact (continuous_abs.tendsto _).comp (hb.sub ha)
  exact le_of_tendsto hlim (Filter.Eventually.of_forall fun n => hreg (rn n) (hrn_pos n) (hrn_lt n))

-- ============================================================================
-- 4. Main Theorem: Complete Proof of `Theorem2_MagnusFenchel_Statement`
-- ============================================================================

/-- Complete formal proof of `DG26.TheoremStatements.Theorem2_MagnusFenchel_Statement`:
    exact spectral norm of `bishopMatrix`, Fenchel's total curvature inequality
    `2π ≤ ∫₀ᴸ κ(s) ds`, and strict violation of the Magnus sufficient threshold `π`. -/
theorem theorem2_magnus_fenchel_full : Theorem2_MagnusFenchel_Statement := by
  intro L B γ F hγC2 hsol hFclosed hγclosed
  rcases hsol with ⟨_hF0, _hγ0, hSO3, hFderiv, hγderiv⟩
  -- Part 1: Exact spectral norm of `bishopMatrix (B.k₁ s) (B.k₂ s)`
  have hspec : ∀ s : ℝ,
      (∀ v : Fin 3 → ℝ,
        (∑ i : Fin 3, ((bishopMatrix (B.k₁ s) (B.k₂ s)).mulVec v i) ^ 2) ≤
          ((B.k₁ s) ^ 2 + (B.k₂ s) ^ 2) * (∑ i : Fin 3, (v i) ^ 2)) ∧
      (∑ i : Fin 3, ((bishopMatrix (B.k₁ s) (B.k₂ s)).mulVec ![1, 0, 0] i) ^ 2) =
        (B.k₁ s) ^ 2 + (B.k₂ s) ^ 2 := by
    intro s
    exact ⟨bishopMatrix_spectral_norm_bound (B.k₁ s) (B.k₂ s),
      bishopMatrix_spectral_norm_attained (B.k₁ s) (B.k₂ s)⟩
  -- Part 2: Fenchel's inequality `2π ≤ ∫₀ᴸ B.κ(s) ds` via Horn (1971)
  have hFenchel : 2 * Real.pi ≤ ∫ s in (0 : ℝ)..L, B.κ s := by
    let T : ℝ → Fin 3 → ℝ := fun s i => F s i 0
    let T' : ℝ → Fin 3 → ℝ := fun s i => B.k₁ s * F s i 1 + B.k₂ s * F s i 2
    have hT_unit : ∀ s, dotProduct (T s) (T s) = 1 := by
      intro s
      simpa [dotProduct, T] using isSO3_col_dot (hSO3 s) 0 0
    have hT'_orth : ∀ s, dotProduct (T' s) (T s) = 0 := by
      intro s
      have h10 : (∑ i : Fin 3, F s i 1 * F s i 0) = 0 := by
        simpa using isSO3_col_dot (hSO3 s) 1 0
      have h20 : (∑ i : Fin 3, F s i 2 * F s i 0) = 0 := by
        simpa using isSO3_col_dot (hSO3 s) 2 0
      have hexp : dotProduct (T' s) (T s) =
          B.k₁ s * (∑ i : Fin 3, F s i 1 * F s i 0) +
          B.k₂ s * (∑ i : Fin 3, F s i 2 * F s i 0) := by
        simp [dotProduct, T, T', Fin.sum_univ_three]
        ring
      rw [hexp, h10, h20]
      ring
    have hT'_normSq : ∀ s, dotProduct (T' s) (T' s) = (B.k₁ s) ^ 2 + (B.k₂ s) ^ 2 := by
      intro s
      have h11 : (∑ i : Fin 3, F s i 1 * F s i 1) = 1 := by
        simpa using isSO3_col_dot (hSO3 s) 1 1
      have h22 : (∑ i : Fin 3, F s i 2 * F s i 2) = 1 := by
        simpa using isSO3_col_dot (hSO3 s) 2 2
      have h12 : (∑ i : Fin 3, F s i 1 * F s i 2) = 0 := by
        simpa using isSO3_col_dot (hSO3 s) 1 2
      have hexp : dotProduct (T' s) (T' s) =
          (B.k₁ s) ^ 2 * (∑ i : Fin 3, F s i 1 * F s i 1) +
          2 * B.k₁ s * B.k₂ s * (∑ i : Fin 3, F s i 1 * F s i 2) +
          (B.k₂ s) ^ 2 * (∑ i : Fin 3, F s i 2 * F s i 2) := by
        simp [dotProduct, T', Fin.sum_univ_three]
        ring
      rw [hexp, h11, h12, h22]
      ring
    have hκ_eq : ∀ s, B.κ s = Real.sqrt (dotProduct (T' s) (T' s)) := by
      intro s
      rw [hT'_normSq s]
      rfl
    have hT_deriv : ∀ s i, HasDerivAt (fun t => T t i) (T' s i) s := by
      intro s i
      have h1 := hasDerivAt_matrix_entry (hFderiv s) i 0
      have hentry : (F s * bishopMatrix (B.k₁ s) (B.k₂ s)) i 0 = T' s i := by
        simp [Matrix.mul_apply, bishopMatrix, T', Fin.sum_univ_three]
        ring
      rw [hentry] at h1
      exact h1
    have hT_cont : ∀ i, Continuous (fun s => T s i) := fun i =>
      continuous_iff_continuousAt.mpr fun s => (hT_deriv s i).continuousAt
    -- Continuity of T' from `ContDiff ℝ 2 γ`
    have hT'_cont : ∀ i, Continuous (fun s => T' s i) := by
      intro i
      have hγi_C2 : ContDiff ℝ 2 (fun t => γ t i) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp hγC2
      have hderiv_γi : deriv (fun t => γ t i) = fun s => T s i := by
        funext s
        exact (hγderiv s i).deriv
      have hTi_C1 : ContDiff ℝ 1 (fun s => T s i) := by
        rw [← hderiv_γi]
        exact (contDiff_succ_iff_deriv (n := 1)).mp hγi_C2 |>.2.2
      have hderiv_Ti : deriv (fun t => T t i) = fun s => T' s i := by
        funext s
        exact (hT_deriv s i).deriv
      rw [← hderiv_Ti]
      exact (contDiff_succ_iff_deriv (n := 0)).mp hTi_C1 |>.2.2.continuous
    have hκ_cont : Continuous B.κ := by
      have hrew : B.κ = fun s => Real.sqrt (dotProduct (T' s) (T' s)) := funext hκ_eq
      rw [hrew]
      refine Real.continuous_sqrt.comp ?_
      dsimp [dotProduct]
      exact continuous_finset_sum _ fun i _ => (hT'_cont i).mul (hT'_cont i)
    -- Endpoint tangent closure: `T L = T 0`
    have hTL : T L = T 0 := by
      ext i
      have hi := congrFun (congrFun hFclosed i) 0
      simpa [T, bishopHolonomyMatrix, Matrix.mul_apply, Fin.sum_univ_three] using hi
    -- Position closure: `∫₀ᴸ T(s) i ds = 0`
    have hint_T_zero : ∀ i : Fin 3, ∫ s in (0 : ℝ)..L, T s i = 0 := by
      intro i
      have hftc : ∫ s in (0 : ℝ)..L, T s i = γ L i - γ 0 i :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hγderiv s i) ((hT_cont i).intervalIntegrable 0 L)
      rw [hftc, congrFun hγclosed i, sub_self]
    -- Spherical arccos distance bounds along `T`
    have harccos_from : ∀ {a b : ℝ}, a ≤ b →
        Real.arccos (dotProduct (T b) (T a)) ≤ ∫ t in a..b, B.κ t := by
      intro a b hab
      have hlip := spherical_arccos_lip hT_unit hT_deriv hT'_orth hT'_cont hκ_eq hκ_cont
        (hT_unit a) hab
      rw [hT_unit a, Real.arccos_one, sub_zero, abs_of_nonneg (Real.arccos_nonneg _)] at hlip
      exact hlip
    have harccos_to : ∀ {a b : ℝ}, a ≤ b →
        Real.arccos (dotProduct (T a) (T b)) ≤ ∫ t in a..b, B.κ t := by
      intro a b hab
      have hlip := spherical_arccos_lip hT_unit hT_deriv hT'_orth hT'_cont hκ_eq hκ_cont
        (hT_unit b) hab
      rw [hT_unit b, Real.arccos_one, zero_sub, abs_neg,
        abs_of_nonneg (Real.arccos_nonneg _)] at hlip
      exact hlip
    -- Proof by contradiction (Horn 1971)
    by_contra! hlt
    set ℓ : ℝ := ∫ s in (0 : ℝ)..L, B.κ s
    have hℓ_nn : 0 ≤ ℓ :=
      intervalIntegral.integral_nonneg (le_of_lt B.hL) fun t _ => Real.sqrt_nonneg _
    let Φ : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, B.κ t
    have hΦ_cont : Continuous Φ :=
      continuous_iff_continuousAt.mpr fun s =>
        (intervalIntegral.integral_hasDerivAt_right
          (hκ_cont.intervalIntegrable 0 s)
          (hκ_cont.stronglyMeasurableAtFilter volume (nhds s))
          hκ_cont.continuousAt).continuousAt
    have hΦ0 : Φ 0 = 0 := intervalIntegral.integral_same
    have hΦL : Φ L = ℓ := rfl
    have hmem : ℓ / 2 ∈ Set.Icc (Φ 0) (Φ L) := by
      rw [hΦ0, hΦL]
      exact ⟨by linarith, by linarith⟩
    rcases intermediate_value_Icc (le_of_lt B.hL) hΦ_cont.continuousOn hmem with ⟨s₁, hs₁, hΦs₁⟩
    have hint_right : ∫ t in s₁..L, B.κ t = ℓ / 2 := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hκ_cont.intervalIntegrable 0 s₁) (hκ_cont.intervalIntegrable s₁ L)
      have h1 : ∫ t in (0 : ℝ)..s₁, B.κ t = ℓ / 2 := hΦs₁
      linarith
    let p : Fin 3 → ℝ := T 0
    let q : Fin 3 → ℝ := T s₁
    have hangle_lt : ∀ s ∈ Set.Icc 0 L,
        Real.arccos (dotProduct (T s) p) + Real.arccos (dotProduct (T s) q) < Real.pi := by
      intro s hs
      rcases le_total s s₁ with hle | hge
      · have h1 : Real.arccos (dotProduct (T s) p) ≤ ∫ t in (0 : ℝ)..s, B.κ t :=
          harccos_from hs.1
        have h2 : Real.arccos (dotProduct (T s) q) ≤ ∫ t in s..s₁, B.κ t :=
          harccos_to hle
        have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hκ_cont.intervalIntegrable 0 s) (hκ_cont.intervalIntegrable s s₁)
        have h3 : ∫ t in (0 : ℝ)..s₁, B.κ t = ℓ / 2 := hΦs₁
        linarith
      · have h1 : Real.arccos (dotProduct (T s) q) ≤ ∫ t in s₁..s, B.κ t :=
          harccos_from hge
        have h2 : Real.arccos (dotProduct (T s) p) ≤ ∫ t in s..L, B.κ t := by
          simpa [p, hTL] using harccos_to hs.2
        have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hκ_cont.intervalIntegrable s₁ s) (hκ_cont.intervalIntegrable s L)
        linarith
    have hpos_dot : ∀ s ∈ Set.Icc 0 L, 0 < dotProduct (T s) (p + q) := by
      intro s hs
      have hlt_pi := hangle_lt s hs
      have hp_abs : |dotProduct (T s) p| ≤ 1 := abs_dotProduct_le_one (hT_unit s) (hT_unit 0)
      have hq_abs : |dotProduct (T s) q| ≤ 1 := abs_dotProduct_le_one (hT_unit s) (hT_unit s₁)
      have ha1 : Real.arccos (dotProduct (T s) p) ∈ Set.Icc 0 Real.pi :=
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      have ha2 : Real.pi - Real.arccos (dotProduct (T s) q) ∈ Set.Icc 0 Real.pi :=
        ⟨by linarith [Real.arccos_le_pi (dotProduct (T s) q)],
         by linarith [Real.arccos_nonneg (dotProduct (T s) q)]⟩
      have hcos_lt :
          Real.cos (Real.pi - Real.arccos (dotProduct (T s) q)) <
            Real.cos (Real.arccos (dotProduct (T s) p)) :=
        Real.strictAntiOn_cos ha1 ha2 (by linarith)
      rw [Real.cos_pi_sub,
        Real.cos_arccos (neg_le_of_abs_le hq_abs) (le_of_abs_le hq_abs),
        Real.cos_arccos (neg_le_of_abs_le hp_abs) (le_of_abs_le hp_abs)] at hcos_lt
      rw [dotProduct_add]
      linarith
    let hfun : ℝ → ℝ := fun s => dotProduct (T s) (p + q)
    have hhfun_cont : Continuous hfun := by
      dsimp [hfun, dotProduct]
      exact continuous_finset_sum _ fun i _ => (hT_cont i).mul continuous_const
    have hint_pos : 0 < ∫ s in (0 : ℝ)..L, hfun s :=
      intervalIntegral.integral_pos B.hL hhfun_cont.continuousOn
        (fun s hs => le_of_lt (hpos_dot s (Set.Ioc_subset_Icc_self hs)))
        ⟨0, ⟨le_refl 0, le_of_lt B.hL⟩, hpos_dot 0 ⟨le_refl 0, le_of_lt B.hL⟩⟩
    have hint_zero : ∫ s in (0 : ℝ)..L, hfun s = 0 := by
      have hsum : ∫ s in (0 : ℝ)..L, hfun s =
          ∑ i : Fin 3, ∫ s in (0 : ℝ)..L, T s i * (p i + q i) := by
        dsimp [hfun, dotProduct]
        exact intervalIntegral.integral_finset_sum fun i _ =>
          ((hT_cont i).mul continuous_const).intervalIntegrable 0 L
      rw [hsum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [intervalIntegral.integral_mul_const, hint_T_zero i, zero_mul]
    linarith
  -- Part 3: Strict violation of the Magnus threshold `π`
  have hMagnus : Real.pi < ∫ s in (0 : ℝ)..L, B.κ s := by
    linarith [Real.pi_pos, hFenchel]
  exact ⟨hspec, hFenchel, hMagnus⟩


end DG26.ProofT2Fenchel
