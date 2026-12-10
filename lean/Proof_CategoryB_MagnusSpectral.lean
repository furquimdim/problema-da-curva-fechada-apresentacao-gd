import TheoremStatements
import Proof_FormalBridges_SE3
import Proof_T3_SpinorODE
import Proof_T3_Equiv
import Proof_T4_Axis
import Proof_Theorem6_Residual
import Proof_T4_Locus
import Proof_T2_Fenchel
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Category B Formalization: Magnus Abelian Collapse, Paley-Wiener Spectral Exclusion & Δ = -2 Branch (DG-26)

Advances Category B formalization in the Lean 4 + Mathlib v4.21.0 kernel:
1. **Block 1 (Theorem 2, Category B Closure — Abelian Magnus Collapse & su(2) Spinorial Norm):**
   - `bishopMatrixOpNorm`, `su2BishopMatrix`, `su2BishopMatrix_opNorm_spec`, `su2BishopMatrix_spinor_ode`,
     `su2BishopMatrix_fenchel_ge_pi`, `unitCircle_su2_magnus_norm_eq_pi`, `unitCircleOmegaB`, `magnusOmega1`
   - `unitCircleOmegaB_comm`: pointwise commutativity annulling all Magnus commutators of order ≥ 2
   - `unitCircle_magnus_norm_exceeds_pi`: `∫₀^{2π} ‖Ω_B(s)‖₂ ds = 2π > π`
   - `unitCircle_magnus_exact_order1`: `NormedSpace.exp ℝ (magnusOmega1 (2 * Real.pi)) = 1`
2. **Block 2 (Theorem 6, Category B Closure — Spectral Exclusion of Finite-Gap Potentials):**
   - `twoParam_torsion_not_constant`: excludes genus `g = 0` (constant torsion) for `α ≠ 0`
   - `superexp_fourier_entire_no_poles`: super-exponential Fourier decay yields an entire function
     on `ℂ` with no finite poles (excluding meromorphic finite-gap potentials of genus `g ≥ 1`)
   - `twoParam_potential_entire_no_poles`: direct instantiation for `z ↦ κ₀ exp(2 i α sin z)`
3. **Block 3 (Exact Characterization of the `Δ = -2` Branch in `SE(3)`):**
   - `twoParam_Delta_neg_two_iff`:
     `floquetTrace κ₀ α = -2 ↔ twoParamA κ₀ α π = 0 ∧ (twoParamB κ₀ α π).im = 0 ∧ |(twoParamB κ₀ α π).re| = 1`

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `grind`, zero `native_decide`.
-/

namespace DG26.ProofCategoryBMagnusSpectral

open DG26.TheoremStatements
open DG26.ProofFormalBridgesSE3
open DG26.ProofT3SpinorODE
open DG26.ProofT3Equiv
open MeasureTheory

-- ============================================================================
-- BLOCK 1: Exact Abelian Collapse of the Magnus Series on the Unit Circle
-- ============================================================================

/-- Exact Euclidean operator (spectral) norm `‖Ω_B(k₁, k₂)‖₂ = √(k₁² + k₂²)` of the
    skew-symmetric Bishop generator `bishopMatrix k₁ k₂ ∈ so(3)`. -/
noncomputable def bishopMatrixOpNorm (k₁ k₂ : ℝ) : ℝ :=
  Real.sqrt (k₁ ^ 2 + k₂ ^ 2)

/-- Verification that `bishopMatrixOpNorm k₁ k₂` is the exact Euclidean spectral norm
    of `bishopMatrix k₁ k₂`: `‖Ω_B v‖₂ ≤ bishopMatrixOpNorm k₁ k₂ * ‖v‖₂` with equality
    attained at `e₁ = ![1, 0, 0]`. -/
lemma bishopMatrixOpNorm_spec (k₁ k₂ : ℝ) :
    (∀ v : Fin 3 → ℝ,
      Real.sqrt (∑ i : Fin 3, ((bishopMatrix k₁ k₂).mulVec v i) ^ 2) ≤
        bishopMatrixOpNorm k₁ k₂ * Real.sqrt (∑ i : Fin 3, (v i) ^ 2)) ∧
    Real.sqrt (∑ i : Fin 3, ((bishopMatrix k₁ k₂).mulVec ![1, 0, 0] i) ^ 2) =
      bishopMatrixOpNorm k₁ k₂ := by
  constructor
  · intro v
    have hsq : (∑ i : Fin 3, ((bishopMatrix k₁ k₂).mulVec v i) ^ 2) ≤
        (k₁ ^ 2 + k₂ ^ 2) * (∑ i : Fin 3, (v i) ^ 2) := by
      have h1 : (∑ i : Fin 3, ((bishopMatrix k₁ k₂).mulVec v i) ^ 2) =
          (k₁ * v 1 + k₂ * v 2) ^ 2 + (k₁ ^ 2 + k₂ ^ 2) * (v 0) ^ 2 := by
        simp [bishopMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        ring
      have h2 : (∑ i : Fin 3, (v i) ^ 2) = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
        simp [Fin.sum_univ_three]
      rw [h1, h2]
      nlinarith [sq_nonneg (k₁ * v 2 - k₂ * v 1)]
    calc Real.sqrt (∑ i : Fin 3, ((bishopMatrix k₁ k₂).mulVec v i) ^ 2)
        ≤ Real.sqrt ((k₁ ^ 2 + k₂ ^ 2) * (∑ i : Fin 3, (v i) ^ 2)) :=
          Real.sqrt_le_sqrt hsq
      _ = bishopMatrixOpNorm k₁ k₂ * Real.sqrt (∑ i : Fin 3, (v i) ^ 2) :=
          Real.sqrt_mul (by positivity) _
  · simp [bishopMatrix, bishopMatrixOpNorm, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Spinorial Bishop generator `M_B(ψ) = !![0, -(1/2)*conj ψ; (1/2)*ψ, 0] ∈ su(2)`
    lifting `Ω_B(k₁, k₂) ∈ so(3)` to the double cover `SU(2) → SO(3)` under the right-invariant
    ODE `U'(s) = U(s) M_B(ψ(s))` (matching `IsSpinorSolution` in `TheoremStatements.lean` (`Statements/`)). -/
noncomputable def su2BishopMatrix (ψ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -(1 / 2 : ℂ) * starRingEnd ℂ ψ; (1 / 2 : ℂ) * ψ, 0]

/-- Exact Hermitian operator (spectral) norm `‖M_B(ψ)‖₂ = ‖ψ‖ / 2 = κ / 2` of the
    spinorial Bishop generator `su2BishopMatrix ψ ∈ su(2)` (since `M_B^* M_B = (‖ψ‖²/4) I₂`).
    In particular, for any closed `C²` curve in `ℝ³`, `∫₀ᴸ ‖M_B(s)‖₂ ds = (1/2) ∫₀ᴸ κ(s) ds ≥ π`,
    violating the strict Moan–Niesen threshold `< π` even in the `SU(2)` double cover. -/
lemma su2BishopMatrix_opNorm_spec (ψ : ℂ) :
    (∀ v : Fin 2 → ℂ,
      Real.sqrt (∑ i : Fin 2, ‖(su2BishopMatrix ψ).mulVec v i‖ ^ 2) =
        (‖ψ‖ / 2) * Real.sqrt (∑ i : Fin 2, ‖v i‖ ^ 2)) ∧
    Real.sqrt (∑ i : Fin 2, ‖(su2BishopMatrix ψ).mulVec ![1, 0] i‖ ^ 2) = ‖ψ‖ / 2 := by
  have hhalf_nonneg : 0 ≤ ‖ψ‖ / 2 := by positivity
  have hvec : ∀ v : Fin 2 → ℂ,
      Real.sqrt (∑ i : Fin 2, ‖(su2BishopMatrix ψ).mulVec v i‖ ^ 2) =
        (‖ψ‖ / 2) * Real.sqrt (∑ i : Fin 2, ‖v i‖ ^ 2) := by
    intro v
    have hsum : (∑ i : Fin 2, ‖(su2BishopMatrix ψ).mulVec v i‖ ^ 2) =
        (‖ψ‖ / 2) ^ 2 * (∑ i : Fin 2, ‖v i‖ ^ 2) := by
      simp only [Fin.sum_univ_two, su2BishopMatrix, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, zero_mul, zero_add, add_zero, norm_mul, norm_neg, norm_div,
        norm_one, Complex.norm_ofNat, Complex.norm_conj]
      ring
    rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hhalf_nonneg]
  refine ⟨hvec, ?_⟩
  have h1 := hvec ![1, 0]
  simpa [Fin.sum_univ_two] using h1

/-- On the unit circle (`ψ ≡ 1`, `L = 2π`), the integrated spinorial spectral norm equals `π`
    exactly, attaining the boundary of the strict Moan–Niesen threshold `< π`. -/
theorem unitCircle_su2_magnus_norm_eq_pi :
    (∫ _ in (0 : ℝ)..(2 * Real.pi), ‖(1 : ℂ)‖ / 2) = Real.pi := by
  rw [intervalIntegral.integral_const]
  simp
  ring

/-- Exact matrix ODE verification: if `(a, b)` satisfies `IsSpinorSolution ψ a b`, then
    `U(s) = su2Matrix (a s) (b s)` satisfies `U'(s) = U(s) * su2BishopMatrix (ψ s)` entrywise. -/
theorem su2BishopMatrix_spinor_ode
    (ψ a b : ℝ → ℂ) (hsol : IsSpinorSolution ψ a b) (s : ℝ) :
    ∀ i j : Fin 2,
      HasDerivAt (fun t => su2Matrix (a t) (b t) i j)
        ((su2Matrix (a s) (b s) * su2BishopMatrix (ψ s)) i j) s := by
  intro i j
  have ha := hsol.2.2.2.1 s
  have hb := hsol.2.2.2.2 s
  have hconj_a : HasDerivAt (fun t => starRingEnd ℂ (a t))
      (starRingEnd ℂ (-(1 / 2 : ℂ) * ψ s * starRingEnd ℂ (b s))) s := by
    simpa [Complex.conjCLE_apply] using
      (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s ha)
  have hconj_b : HasDerivAt (fun t => starRingEnd ℂ (b t))
      (starRingEnd ℂ ((1 / 2 : ℂ) * ψ s * starRingEnd ℂ (a s))) s := by
    simpa [Complex.conjCLE_apply] using
      (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s hb)
  fin_cases i <;> fin_cases j
  · simpa [su2Matrix, su2BishopMatrix, Matrix.mul_apply, Fin.sum_univ_two, mul_comm, mul_left_comm,
      mul_assoc] using ha
  · have hneg := hconj_b.neg
    refine hneg.congr_deriv ?_
    simp [su2Matrix, su2BishopMatrix, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
    ring
  · simpa [su2Matrix, su2BishopMatrix, Matrix.mul_apply, Fin.sum_univ_two, mul_comm, mul_left_comm,
      mul_assoc] using hb
  · refine hconj_a.congr_deriv ?_
    simp [su2Matrix, su2BishopMatrix, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
    ring

/-- General Fenchel violation in the `SU(2)` double cover: for every closed `C²` curve in `ℝ³`
    equipped with a Bishop frame `B`, the integrated spinorial spectral norm satisfies
    `∫₀ᴸ ‖M_B(s)‖₂ ds = (1/2) ∫₀ᴸ κ(s) ds ≥ π`, violating the strict Moan–Niesen criterion `< π`. -/
theorem su2BishopMatrix_fenchel_ge_pi
    (L : ℝ) (B : BishopCurvatureData L)
    (γ : ℝ → Fin 3 → ℝ) (F : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hγ_c2 : ContDiff ℝ 2 γ)
    (hsol : IsBishopSolution B γ F)
    (hpos : PositionClosed γ L)
    (hframe : BishopFrameClosed F L B.θ_B) :
    Real.pi ≤ ∫ s in (0 : ℝ)..L, ‖B.ψ s‖ / 2 := by
  have hfenchel :=
    DG26.ProofT2Fenchel.theorem2_magnus_fenchel_full L B γ F hγ_c2 hsol hframe hpos
  have hκ_eq : ∀ s : ℝ, ‖B.ψ s‖ = B.κ s := by
    intro s
    simp only [BishopCurvatureData.ψ, BishopCurvatureData.κ, complexCurvature,
      Complex.norm_def, Complex.normSq_apply]
    simp [sq]
  have hint : (∫ s in (0 : ℝ)..L, ‖B.ψ s‖ / 2) = (∫ s in (0 : ℝ)..L, B.κ s) / 2 := by
    simp_rw [hκ_eq]
    rw [intervalIntegral.integral_div]
  rw [hint]
  linarith [hfenchel.2.1]

/-- Constant Bishop generator `Ω_B(s) ≡ bishopMatrix 1 0` along the unit circle. -/
def unitCircleOmegaB : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ => bishopMatrix 1 0

/-- First-order Magnus generator `Ω₁(t) = ∫₀ᵗ Ω_B(s) ds = t • bishopMatrix 1 0` on the unit circle. -/
def magnusOmega1 (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  t • bishopMatrix 1 0

/-- Pointwise commutativity of `unitCircleOmegaB`, annihilating all Magnus commutators
    of order `≥ 2` (`[Ω_B(s₁), Ω_B(s₂)] = 0`). -/
theorem unitCircleOmegaB_comm :
    ∀ s₁ s₂, unitCircleOmegaB s₁ * unitCircleOmegaB s₂ = unitCircleOmegaB s₂ * unitCircleOmegaB s₁ :=
  fun _ _ => rfl

/-- The integrated spectral norm `∫₀^{2π} ‖Ω_B(s)‖₂ ds = 2π` strictly exceeds the
    classical Moan–Niesen Magnus convergence threshold `π`. -/
theorem unitCircle_magnus_norm_exceeds_pi :
    (∫ _ in (0 : ℝ)..(2 * Real.pi), bishopMatrixOpNorm 1 0) = 2 * Real.pi ∧
    Real.pi < (∫ _ in (0 : ℝ)..(2 * Real.pi), bishopMatrixOpNorm 1 0) := by
  have hnorm : bishopMatrixOpNorm 1 0 = 1 := by
    simp [bishopMatrixOpNorm]
  have hint : (∫ s in (0 : ℝ)..(2 * Real.pi), bishopMatrixOpNorm 1 0) = 2 * Real.pi := by
    rw [hnorm, intervalIntegral.integral_const]
    simp
  exact ⟨hint, by rw [hint]; linarith [Real.pi_pos]⟩

private lemma circleFrame_one_hasDerivAt (s : ℝ) :
    HasDerivAt (circleFrame 1) (circleFrame 1 s * bishopMatrix 1 0) s := by
  have hmat : bishopMatrix 1 0 = frenetMatrix 1 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bishopMatrix, frenetMatrix]
  rw [hmat]
  rw [hasDerivAt_pi]
  intro i
  rw [hasDerivAt_pi]
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [circleFrame, frenetMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  · exact Real.hasDerivAt_cos s
  · exact (Real.hasDerivAt_sin s).neg
  · exact hasDerivAt_const s (0 : ℝ)
  · exact Real.hasDerivAt_sin s
  · exact Real.hasDerivAt_cos s
  · exact hasDerivAt_const s (0 : ℝ)
  · exact hasDerivAt_const s (0 : ℝ)
  · exact hasDerivAt_const s (0 : ℝ)
  · exact hasDerivAt_const s (1 : ℝ)

private lemma exp_magnusOmega1_eq_circleFrame (t : ℝ) :
    NormedSpace.exp ℝ (magnusOmega1 t) = circleFrame 1 t := by
  letI : NormedRing (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.linftyOpNormedAlgebra
  set A : Matrix (Fin 3) (Fin 3) ℝ := bishopMatrix 1 0
  set H : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun s => circleFrame 1 s * NormedSpace.exp ℝ ((-s) • A)
  have hH_deriv : ∀ s : ℝ, HasDerivAt H 0 s := by
    intro s
    have hF : HasDerivAt (circleFrame 1) (circleFrame 1 s * A) s :=
      circleFrame_one_hasDerivAt s
    have hG_base : HasDerivAt (fun u : ℝ => NormedSpace.exp ℝ (u • A))
        (NormedSpace.exp ℝ ((-s) • A) * A) (-s) := by
      simpa [mul_comm] using (hasDerivAt_exp_smul_const (𝕂 := ℝ) A (-s))
    have hG : HasDerivAt (fun u : ℝ => NormedSpace.exp ℝ ((-u) • A))
        (NormedSpace.exp ℝ ((-s) • A) * (-A)) s := by
      have hneg : HasDerivAt (fun u : ℝ => -u) (-1 : ℝ) s := (hasDerivAt_id s).neg
      have hcomp := hG_base.scomp s hneg
      convert hcomp using 1
      simp
    have hcomm : Commute A (NormedSpace.exp ℝ ((-s) • A)) := by
      have h1 : Commute A ((-s) • A) := (Commute.refl A).smul_right (-s)
      exact h1.exp_right ℝ
    have hmul := hF.mul hG
    convert hmul using 1
    calc (0 : Matrix (Fin 3) (Fin 3) ℝ)
        = circleFrame 1 s * (A * NormedSpace.exp ℝ ((-s) • A)) +
            -(circleFrame 1 s * (NormedSpace.exp ℝ ((-s) • A) * A)) := by
          rw [hcomm.eq, add_neg_cancel]
      _ = circleFrame 1 s * A * NormedSpace.exp ℝ ((-s) • A) +
            circleFrame 1 s * (NormedSpace.exp ℝ ((-s) • A) * -A) := by
          simp [Matrix.mul_assoc]
  have hH_const : H t = H 0 :=
    is_const_of_deriv_eq_zero (fun s => (hH_deriv s).differentiableAt)
      (fun s => (hH_deriv s).deriv) t 0
  have hH0 : H 0 = 1 := by
    have hF0 : circleFrame 1 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [circleFrame]
    simp [H, hF0, NormedSpace.exp_zero]
  have hHt : circleFrame 1 t * NormedSpace.exp ℝ ((-t) • A) = 1 := hH_const.trans hH0
  have hinv : NormedSpace.exp ℝ ((-t) • A) * NormedSpace.exp ℝ (t • A) = 1 := by
    have hcomm : Commute ((-t) • A) (t • A) :=
      ((Commute.refl A).smul_left (-t)).smul_right t
    rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero]
  calc NormedSpace.exp ℝ (magnusOmega1 t)
      = 1 * NormedSpace.exp ℝ (t • A) := by simp [magnusOmega1, A]
    _ = (circleFrame 1 t * NormedSpace.exp ℝ ((-t) • A)) * NormedSpace.exp ℝ (t • A) := by
        rw [hHt]
    _ = circleFrame 1 t * (NormedSpace.exp ℝ ((-t) • A) * NormedSpace.exp ℝ (t • A)) := by
        rw [Matrix.mul_assoc]
    _ = circleFrame 1 t := by rw [hinv, Matrix.mul_one]

/-- Exact closure of the order-1 Magnus exponential on the unit circle:
    `exp(Ω₁(2π)) = exp(2π Ω_B) = I₃`, proving formally that the Moan–Niesen bound
    `∫ ‖Ω_B‖₂ < π` is sufficient, NOT necessary. -/
theorem unitCircle_magnus_exact_order1 :
    NormedSpace.exp ℝ (magnusOmega1 (2 * Real.pi)) = 1 := by
  rw [exp_magnusOmega1_eq_circleFrame]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [circleFrame, Real.cos_two_pi, Real.sin_two_pi]

-- ============================================================================
-- BLOCK 2: Spectral Exclusion of Finite-Gap Potentials (Paley–Wiener)
-- ============================================================================

/-- Exclusion of genus `g = 0` finite-gap potentials (which require constant torsion):
    for `α ≠ 0`, `τ(s) = 2 α cos s` is non-constant. -/
theorem twoParam_torsion_not_constant (α : ℝ) (hα : α ≠ 0) :
    ¬ ∃ c : ℝ, ∀ s : ℝ, 2 * α * Real.cos s = c := by
  rintro ⟨c, hc⟩
  have h0 := hc 0
  have hpi := hc Real.pi
  simp [Real.cos_zero, Real.cos_pi] at h0 hpi
  apply hα
  linarith

/-- Any entire (complex-differentiable on `ℂ`) function cannot have a pole at any `z₀ ∈ ℂ`. -/
private lemma entire_no_poles {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z₀ : ℂ) :
    ¬ Filter.Tendsto (fun z => ‖f z‖) (nhdsWithin z₀ {z₀}ᶜ) Filter.atTop := by
  intro htop
  have hcont : ContinuousAt (fun z => ‖f z‖) z₀ :=
    continuous_norm.continuousAt.comp (hf.continuous.continuousAt)
  have hnhds : Filter.Tendsto (fun z => ‖f z‖) (nhdsWithin z₀ {z₀}ᶜ) (nhds ‖f z₀‖) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hne : Filter.NeBot (nhdsWithin z₀ {z₀}ᶜ) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_compl_singleton]
    trivial
  have h1 : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, ‖f z‖ < ‖f z₀‖ + 1 :=
    hnhds.eventually (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, ‖f z₀‖ + 1 ≤ ‖f z‖ :=
    htop.eventually (Filter.eventually_ge_atTop (‖f z₀‖ + 1))
  obtain ⟨z, hz1, hz2⟩ := (h1.and h2).exists
  linarith

private lemma nat_le_two_pow (k : ℕ) : (k : ℝ) ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ]
    linarith

private lemma summable_int_pow_div_factorial (C A : ℝ) :
    Summable (fun n : ℤ => C * (A ^ n.natAbs / (Nat.factorial n.natAbs : ℝ))) := by
  have hu : Summable (fun k : ℕ => C * (A ^ k / (Nat.factorial k : ℝ))) :=
    (Real.summable_pow_div_factorial A).mul_left C
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa only [Int.natAbs_natCast] using hu
  · simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hu

/-- **Paley–Wiener Entireness & Pole-Exclusion Theorem (Category B, Theorem 6):**
    Any Fourier series `f(z) = ∑'_{n ∈ ℤ} c_n e^{i n z}` with super-exponentially decaying
    coefficients `‖c_n‖ ≤ C · A^{|n|} / |n|!` extends to an entire function on `ℂ`
    (`Differentiable ℂ f`) and therefore admits no finite poles in `ℂ` (excluding all
    meromorphic finite-gap potentials of genus `g ≥ 1` with finite poles). -/
private lemma norm_exp_I_int_mul_le {R : ℝ} (n : ℤ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    ‖Complex.exp (Complex.I * (n : ℂ) * z)‖ ≤ (Real.exp R) ^ n.natAbs := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [Complex.norm_exp]
  have hnorm_in : ‖Complex.I * (n : ℂ)‖ = (n.natAbs : ℝ) := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, ← Int.cast_abs,
      Int.abs_eq_natAbs, Int.cast_natCast]
  have hre : (Complex.I * (n : ℂ) * z).re ≤ (n.natAbs : ℝ) * R := by
    calc (Complex.I * (n : ℂ) * z).re
        ≤ ‖Complex.I * (n : ℂ) * z‖ := Complex.re_le_norm _
      _ = ‖Complex.I * (n : ℂ)‖ * ‖z‖ := norm_mul _ _
      _ = (n.natAbs : ℝ) * ‖z‖ := by rw [hnorm_in]
      _ ≤ (n.natAbs : ℝ) * R :=
          mul_le_mul_of_nonneg_left (le_of_lt hz) (Nat.cast_nonneg _)
  calc Real.exp (Complex.I * (n : ℂ) * z).re
      ≤ Real.exp ((n.natAbs : ℝ) * R) := Real.exp_le_exp.mpr hre
    _ = (Real.exp R) ^ n.natAbs := by rw [Real.exp_nat_mul]

private lemma superexp_term_hasDerivAt (c : ℂ) (n : ℤ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => c * Complex.exp (Complex.I * (n : ℂ) * w))
      (c * (Complex.I * (n : ℂ)) * Complex.exp (Complex.I * (n : ℂ) * z)) z := by
  have hlin : HasDerivAt (fun w : ℂ => Complex.I * (n : ℂ) * w) (Complex.I * (n : ℂ)) z := by
    simpa only [mul_one] using (hasDerivAt_id z).const_mul (Complex.I * (n : ℂ))
  have hexp := (Complex.hasDerivAt_exp (Complex.I * (n : ℂ) * z)).comp z hlin
  convert hexp.const_mul c using 1
  ring

private lemma superexp_term_deriv_bound {C A R : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    {c : ℂ} {n : ℤ} (hcn : ‖c‖ ≤ C * (A ^ n.natAbs / (Nat.factorial n.natAbs : ℝ)))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    ‖c * (Complex.I * (n : ℂ)) * Complex.exp (Complex.I * (n : ℂ) * z)‖ ≤
      C * ((2 * A * Real.exp R) ^ n.natAbs / (Nat.factorial n.natAbs : ℝ)) := by
  have hk_le : (n.natAbs : ℝ) ≤ (2 : ℝ) ^ n.natAbs := nat_le_two_pow n.natAbs
  have hexp : ‖Complex.exp (Complex.I * (n : ℂ) * z)‖ ≤ (Real.exp R) ^ n.natAbs :=
    norm_exp_I_int_mul_le n hz
  have hnorm_in : ‖Complex.I * (n : ℂ)‖ = (n.natAbs : ℝ) := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, ← Int.cast_abs,
      Int.abs_eq_natAbs, Int.cast_natCast]
  have hfac_nonneg : 0 ≤ C * (A ^ n.natAbs / (Nat.factorial n.natAbs : ℝ)) := by positivity
  have hstep1 : ‖c‖ * (n.natAbs : ℝ) ≤
      (C * (A ^ n.natAbs / (Nat.factorial n.natAbs : ℝ))) * (2 : ℝ) ^ n.natAbs :=
    mul_le_mul hcn hk_le (Nat.cast_nonneg _) hfac_nonneg
  have hstep2 : ‖c‖ * (n.natAbs : ℝ) * ‖Complex.exp (Complex.I * (n : ℂ) * z)‖ ≤
      (C * (A ^ n.natAbs / (Nat.factorial n.natAbs : ℝ))) * (2 : ℝ) ^ n.natAbs *
        (Real.exp R) ^ n.natAbs :=
    mul_le_mul hstep1 hexp (norm_nonneg _) (mul_nonneg hfac_nonneg (by positivity))
  calc ‖c * (Complex.I * (n : ℂ)) * Complex.exp (Complex.I * (n : ℂ) * z)‖
      = ‖c‖ * (n.natAbs : ℝ) * ‖Complex.exp (Complex.I * (n : ℂ) * z)‖ := by
        rw [norm_mul, norm_mul, hnorm_in]
    _ ≤ (C * (A ^ n.natAbs / (Nat.factorial n.natAbs : ℝ))) * (2 : ℝ) ^ n.natAbs *
          (Real.exp R) ^ n.natAbs := hstep2
    _ = C * ((2 * A * Real.exp R) ^ n.natAbs / (Nat.factorial n.natAbs : ℝ)) := by
        rw [mul_pow, mul_pow]
        ring

theorem superexp_fourier_entire_no_poles (c : ℤ → ℂ)
    (hc : ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧
      ∀ n : ℤ, ‖c n‖ ≤ C * (A ^ n.natAbs / (Nat.factorial n.natAbs : ℝ))) :
    let f : ℂ → ℂ := fun z => ∑' n : ℤ, c n * Complex.exp (Complex.I * (n : ℂ) * z)
    Differentiable ℂ f ∧
    ∀ z₀ : ℂ, ¬ Filter.Tendsto (fun z => ‖f z‖) (nhdsWithin z₀ {z₀}ᶜ) Filter.atTop := by
  intro f
  obtain ⟨C, A, hC, hA, hbound⟩ := hc
  have hdiff : Differentiable ℂ f := by
    intro z₀
    set R : ℝ := ‖z₀‖ + 1
    have hR : 0 < R := by positivity
    have hu_sum : Summable (fun n : ℤ =>
        C * ((2 * A * Real.exp R) ^ n.natAbs / (Nat.factorial n.natAbs : ℝ))) :=
      summable_int_pow_div_factorial C (2 * A * Real.exp R)
    have hg0_sum : Summable (fun n : ℤ => c n * Complex.exp (Complex.I * (n : ℂ) * (0 : ℂ))) := by
      have hmaj : Summable (fun n : ℤ => C * (A ^ n.natAbs / (Nat.factorial n.natAbs : ℝ))) :=
        summable_int_pow_div_factorial C A
      refine Summable.of_norm_bounded hmaj (fun n => ?_)
      simp only [mul_zero, Complex.exp_zero, mul_one]
      exact hbound n
    have hz0_mem : z₀ ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hderiv := hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
      (convex_ball (0 : ℂ) R).isPreconnected
      (fun n z _ => superexp_term_hasDerivAt (c n) n z)
      (fun n z hz => superexp_term_deriv_bound hC hA (hbound n) hz)
      (Metric.mem_ball_self hR) hg0_sum hz0_mem
    exact hderiv.differentiableAt
  exact ⟨hdiff, entire_no_poles hdiff⟩

/-- Direct instantiation of entireness and pole-exclusion for the two-parameter Bishop
    curvature potential `z ↦ κ₀ exp(2 i α sin z)`. -/
theorem twoParam_potential_entire_no_poles (κ₀ α : ℝ) :
    let g : ℂ → ℂ := fun z => (κ₀ : ℂ) * Complex.exp (2 * Complex.I * (α : ℂ) * Complex.sin z)
    Differentiable ℂ g ∧
    ∀ z₀ : ℂ, ¬ Filter.Tendsto (fun z => ‖g z‖) (nhdsWithin z₀ {z₀}ᶜ) Filter.atTop := by
  intro g
  have hdiff : Differentiable ℂ g :=
    (Complex.differentiable_exp.comp
      ((differentiable_const (2 * Complex.I * (α : ℂ))).mul Complex.differentiable_sin)).const_mul (κ₀ : ℂ)
  exact ⟨hdiff, entire_no_poles hdiff⟩

-- ============================================================================
-- BLOCK 3: Exact Characterization of the Δ = -2 Branch in SE(3)
-- ============================================================================

/-- **Exact Characterization of the `Δ = -2` Branch in `SE(3)`:**
    For `κ₀ > 0` and `α ∈ ℝ`, `floquetTrace κ₀ α = -2` holds if and only if
    `a(π) = 0`, `Im b(π) = 0`, and `|Re b(π)| = 1`. -/
theorem twoParam_Delta_neg_two_iff (κ₀ α : ℝ) (hκ : 0 < κ₀) :
    floquetTrace (κ₀ : ℂ) (α : ℂ) = -2 ↔
      DG26.ProofTheorem6Residual.twoParamA κ₀ α Real.pi = 0 ∧
      (DG26.ProofTheorem6Residual.twoParamB κ₀ α Real.pi).im = 0 ∧
      |(DG26.ProofTheorem6Residual.twoParamB κ₀ α Real.pi).re| = 1 := by
  set a := DG26.ProofTheorem6Residual.twoParamA κ₀ α Real.pi
  set b := DG26.ProofTheorem6Residual.twoParamB κ₀ α Real.pi
  have hS : IsSpinorSolution (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ))
      (DG26.ProofTheorem6Residual.twoParamA κ₀ α) (DG26.ProofTheorem6Residual.twoParamB κ₀ α) := by
    have h := theorem3_chen_classical_frenet (2 * Real.pi) (twoParamFamily κ₀ α hκ)
    rwa [DG26.ProofT4Locus.complexBishopCurvature_twoParam] at h
  have hnorm : a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 = 1 :=
    normSq_add_eq_one_of_isSU2 (hS.2.2.1 Real.pi)
  have htr : floquetTrace (κ₀ : ℂ) (α : ℂ) = ((2 - 4 * b.re ^ 2 : ℝ) : ℂ) :=
    DG26.ProofT4Locus.floquetTrace_eq_two_sub_four_sq κ₀ α hκ
  constructor
  · intro h
    rw [htr] at h
    have hreal : (2 - 4 * b.re ^ 2 : ℝ) = -2 := by
      exact_mod_cast h
    have hbre_sq : b.re ^ 2 = 1 := by linarith
    have hbre_abs : |b.re| = 1 := by
      have : |b.re| ^ 2 = 1 ^ 2 := by rw [sq_abs]; linarith
      exact (sq_eq_sq₀ (abs_nonneg _) (by norm_num)).mp this
    have hare : a.re = 0 := by
      nlinarith [sq_nonneg a.re, sq_nonneg a.im, sq_nonneg b.im]
    have haim : a.im = 0 := by
      nlinarith [sq_nonneg a.re, sq_nonneg a.im, sq_nonneg b.im]
    have hbim : b.im = 0 := by
      nlinarith [sq_nonneg a.re, sq_nonneg a.im, sq_nonneg b.im]
    refine ⟨Complex.ext hare haim, hbim, hbre_abs⟩
  · rintro ⟨_, _, hbre_abs⟩
    have hbre_sq : b.re ^ 2 = 1 := by
      rw [← sq_abs, hbre_abs, one_pow]
    rw [htr, hbre_sq]
    norm_num

end DG26.ProofCategoryBMagnusSpectral
