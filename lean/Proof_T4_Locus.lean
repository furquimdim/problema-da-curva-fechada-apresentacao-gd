import TheoremStatements
import Proof_T4_Axis
import Proof_T3_SpinorODE
import Proof_T3_Equiv
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Proof of Theorem 4: Frame-Closure Locus Characterization, Zariski-Density & Non-Algebraicity (DG-26)

Proves directly against the immutable `TheoremStatements.lean` (`Statements/`):
1. `theorem4_frame_closure_locus_char`:
   `p ∈ FrameClosureLocus ↔ 0 < p 0 ∧ (floquetTrace (p 0) (p 1) = 2 ∨ floquetTrace (p 0) (p 1) = -2)`.
2. `theorem4_zariski_dense`:
   Every `P : MvPolynomial (Fin 2) ℝ` vanishing on `FrameClosureLocus` is `P = 0`.
3. `theorem4_non_algebraic`:
   `FrameClosureLocus` is not the zero locus in `ℝ_{>0} × ℝ` of any finite system of real
   polynomials `S : Finset (MvPolynomial (Fin 2) ℝ)`.

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `grind`, zero `native_decide`.
-/

namespace DG26.ProofT4Locus

open DG26.TheoremStatements
open DG26.ProofT3SpinorODE
open DG26.ProofT3Equiv
open MeasureTheory

-- ============================================================================
-- 1. Two-Parameter Family Phase, Holonomy & Real Floquet Trace Identity
-- ============================================================================

private lemma bishopPhase_twoParam (κ₀ α : ℝ) (hκ : 0 < κ₀) (s : ℝ) :
    bishopPhase (twoParamFamily κ₀ α hκ).τ s = 2 * α * Real.sin s := by
  unfold bishopPhase twoParamFamily
  dsimp only
  have h1 : (fun ξ : ℝ => 2 * α * Real.cos ξ) = fun ξ => (2 * α) * Real.cos ξ := rfl
  rw [h1, intervalIntegral.integral_const_mul, integral_cos, Real.sin_zero, sub_zero]

lemma complexBishopCurvature_twoParam (κ₀ α : ℝ) (hκ : 0 < κ₀) :
    complexBishopCurvature (twoParamFamily κ₀ α hκ) =
      twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ) := by
  ext s
  unfold complexBishopCurvature twoParamBishopCurvature
  rw [bishopPhase_twoParam κ₀ α hκ s]
  change (κ₀ : ℂ) * Complex.exp (Complex.I * ((2 * α * Real.sin s : ℝ) : ℂ)) =
    (κ₀ : ℂ) * Complex.exp (2 * Complex.I * (α : ℂ) * (Real.sin s : ℂ))
  congr 2
  push_cast
  ring

private lemma twoParamBishopCurvature_continuous (κ₀ α : ℂ) :
    Continuous (twoParamBishopCurvature κ₀ α) := by
  unfold twoParamBishopCurvature
  fun_prop

private lemma twoParamBishopCurvature_conj (κ₀ α : ℝ) (s : ℝ) :
    starRingEnd ℂ (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ) s) =
      twoParamBishopCurvature (κ₀ : ℂ) (-(α : ℂ)) s := by
  unfold twoParamBishopCurvature
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma twoParamBishopCurvature_norm_real (κ₀ α : ℝ) (s : ℝ) :
    ‖twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ) s‖ = |κ₀| := by
  unfold twoParamBishopCurvature
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hexp : 2 * Complex.I * (α : ℂ) * (Real.sin s : ℂ) =
      ((2 * α * Real.sin s : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma continuous_chenPair {ψ : ℝ → ℂ} (hψ : Continuous ψ) :
    ∀ m : ℕ, Continuous (chenI ψ m) ∧ Continuous (chenJ ψ m)
  | 0 => by
    constructor
    · exact continuous_const
    · have hint : Continuous (fun s : ℝ => ∫ t in (0 : ℝ)..s, ψ t) :=
        intervalIntegral.continuous_primitive (fun a b => hψ.intervalIntegrable a b) 0
      exact continuous_const.mul hint
  | m + 1 => by
    obtain ⟨_, hJ⟩ := continuous_chenPair hψ m
    have hI : Continuous (chenI ψ (m + 1)) := by
      have hprod : Continuous (fun t => ψ t * starRingEnd ℂ (chenJ ψ m t)) :=
        hψ.mul (Complex.continuous_conj.comp hJ)
      have hint : Continuous (fun s : ℝ => ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (chenJ ψ m t)) :=
        intervalIntegral.continuous_primitive (fun a b => hprod.intervalIntegrable a b) 0
      exact continuous_const.mul hint
    refine ⟨hI, ?_⟩
    have hprod : Continuous (fun t => ψ t * starRingEnd ℂ (chenI ψ (m + 1) t)) :=
      hψ.mul (Complex.continuous_conj.comp hI)
    have hint : Continuous (fun s : ℝ => ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (chenI ψ (m + 1) t)) :=
      intervalIntegral.continuous_primitive (fun a b => hprod.intervalIntegrable a b) 0
    exact continuous_const.mul hint

private lemma intervalIntegral_conj_eq {f : ℝ → ℂ} (hf : Continuous f) (s : ℝ) :
    ∫ t in (0 : ℝ)..s, starRingEnd ℂ (f t) = starRingEnd ℂ (∫ t in (0 : ℝ)..s, f t) :=
  Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
    (hf.intervalIntegrable (μ := volume) 0 s)

private lemma holoChen_eq_chen_of_conj {ψ : ℝ → ℂ} (hψ : Continuous ψ) :
    ∀ (m : ℕ) (s : ℝ),
      holoChenI ψ (fun t => starRingEnd ℂ (ψ t)) m s = chenI ψ m s ∧
      holoChenJ ψ (fun t => starRingEnd ℂ (ψ t)) m s = starRingEnd ℂ (chenJ ψ m s)
  | 0, s => by
    constructor
    · rfl
    · change (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, starRingEnd ℂ (ψ t) =
        starRingEnd ℂ ((1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t)
      rw [intervalIntegral_conj_eq hψ s, map_mul]
      simp [map_ofNat]
  | m + 1, s => by
    have hI_all : ∀ u : ℝ,
        holoChenI ψ (fun t => starRingEnd ℂ (ψ t)) (m + 1) u = chenI ψ (m + 1) u := by
      intro u
      change -(1 / 2 : ℂ) * ∫ t in (0 : ℝ)..u, ψ t * holoChenJ ψ (fun t => starRingEnd ℂ (ψ t)) m t =
        -(1 / 2 : ℂ) * ∫ t in (0 : ℝ)..u, ψ t * starRingEnd ℂ (chenJ ψ m t)
      congr 1
      exact intervalIntegral.integral_congr (fun t _ => by rw [(holoChen_eq_chen_of_conj hψ m t).2])
    refine ⟨hI_all s, ?_⟩
    change (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s,
        starRingEnd ℂ (ψ t) * holoChenI ψ (fun t => starRingEnd ℂ (ψ t)) (m + 1) t =
      starRingEnd ℂ ((1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (chenI ψ (m + 1) t))
    have hcont : Continuous (fun t => ψ t * starRingEnd ℂ (chenI ψ (m + 1) t)) :=
      hψ.mul (Complex.continuous_conj.comp (continuous_chenPair hψ (m + 1)).1)
    rw [map_mul, ← intervalIntegral_conj_eq hcont s]
    have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp [map_ofNat]
    rw [hhalf]
    congr 1
    exact intervalIntegral.integral_congr (fun t _ => by
      rw [hI_all t, map_mul, Complex.conj_conj])

private lemma chen_conj_eq {ψ : ℝ → ℂ} (hψ : Continuous ψ) :
    ∀ (m : ℕ) (s : ℝ),
      chenI (fun t => starRingEnd ℂ (ψ t)) m s = starRingEnd ℂ (chenI ψ m s) ∧
      chenJ (fun t => starRingEnd ℂ (ψ t)) m s = starRingEnd ℂ (chenJ ψ m s)
  | 0, s => by
    constructor
    · simp [chenI, chenPair]
    · change (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, starRingEnd ℂ (ψ t) =
        starRingEnd ℂ ((1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t)
      rw [intervalIntegral_conj_eq hψ s, map_mul]
      simp [map_ofNat]
  | m + 1, s => by
    have hI_all : ∀ u : ℝ,
        chenI (fun t => starRingEnd ℂ (ψ t)) (m + 1) u = starRingEnd ℂ (chenI ψ (m + 1) u) := by
      intro u
      change -(1 / 2 : ℂ) * ∫ t in (0 : ℝ)..u,
          starRingEnd ℂ (ψ t) * starRingEnd ℂ (chenJ (fun t => starRingEnd ℂ (ψ t)) m t) =
        starRingEnd ℂ (-(1 / 2 : ℂ) * ∫ t in (0 : ℝ)..u, ψ t * starRingEnd ℂ (chenJ ψ m t))
      have hcont : Continuous (fun t => ψ t * starRingEnd ℂ (chenJ ψ m t)) :=
        hψ.mul (Complex.continuous_conj.comp (continuous_chenPair hψ m).2)
      rw [map_mul, ← intervalIntegral_conj_eq hcont u]
      have hnhalf : starRingEnd ℂ (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by simp [map_ofNat]
      rw [hnhalf]
      congr 1
      exact intervalIntegral.integral_congr (fun t _ => by
        rw [(chen_conj_eq hψ m t).2, map_mul])
    refine ⟨hI_all s, ?_⟩
    change (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s,
        starRingEnd ℂ (ψ t) * starRingEnd ℂ (chenI (fun t => starRingEnd ℂ (ψ t)) (m + 1) t) =
      starRingEnd ℂ ((1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (chenI ψ (m + 1) t))
    have hcont : Continuous (fun t => ψ t * starRingEnd ℂ (chenI ψ (m + 1) t)) :=
      hψ.mul (Complex.continuous_conj.comp (continuous_chenPair hψ (m + 1)).1)
    rw [map_mul, ← intervalIntegral_conj_eq hcont s]
    have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp [map_ofNat]
    rw [hhalf]
    congr 1
    exact intervalIntegral.integral_congr (fun t _ => by
      rw [hI_all t, map_mul])

/-- Spinor solution components `(a, b)` for real `(κ₀, α)` via the Chen series. -/
private noncomputable def twoParamA (κ₀ α : ℝ) (s : ℝ) : ℂ :=
  ∑' m : ℕ, chenI (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) m s

private noncomputable def twoParamB (κ₀ α : ℝ) (s : ℝ) : ℂ :=
  ∑' m : ℕ, chenJ (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) m s

private lemma twoParam_holoChen_eq (κ₀ α : ℝ) (m : ℕ) (s : ℝ) :
    holoChenI (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ))
      (twoParamBishopCurvature (κ₀ : ℂ) (-(α : ℂ))) m s =
      chenI (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) m s ∧
    holoChenI (twoParamBishopCurvature (κ₀ : ℂ) (-(α : ℂ)))
      (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) m s =
      starRingEnd ℂ (chenI (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) m s) := by
  set ψ := twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)
  have hψ_cont : Continuous ψ := twoParamBishopCurvature_continuous (κ₀ : ℂ) (α : ℂ)
  have hψm : twoParamBishopCurvature (κ₀ : ℂ) (-(α : ℂ)) = fun t => starRingEnd ℂ (ψ t) := by
    ext t; exact (twoParamBishopCurvature_conj κ₀ α t).symm
  rw [hψm]
  constructor
  · exact (holoChen_eq_chen_of_conj hψ_cont m s).1
  · have hψb_cont : Continuous (fun t => starRingEnd ℂ (ψ t)) :=
      Complex.continuous_conj.comp hψ_cont
    have h1 := (holoChen_eq_chen_of_conj hψb_cont m s).1
    have h2 : (fun t => starRingEnd ℂ (starRingEnd ℂ (ψ t))) = ψ := by ext t; simp
    rw [h2] at h1
    rw [h1, (chen_conj_eq hψ_cont m s).1]

private lemma floquetTrace_real_eq (κ₀ α : ℝ) :
    floquetTrace (κ₀ : ℂ) (α : ℂ) = ((2 * (twoParamA κ₀ α (2 * Real.pi)).re : ℝ) : ℂ) := by
  set ψ := twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)
  set ψm := twoParamBishopCurvature (κ₀ : ℂ) (-(α : ℂ))
  have hψ_cont : Continuous ψ := twoParamBishopCurvature_continuous (κ₀ : ℂ) (α : ℂ)
  have hψm_cont : Continuous ψm := twoParamBishopCurvature_continuous (κ₀ : ℂ) (-(α : ℂ))
  have hsum : Summable (fun m : ℕ => chenI ψ m (2 * Real.pi)) := by
    have h := (DG26.ProofT4Axis.holoChen_summable ψ ψm |κ₀| (abs_nonneg κ₀)
      (fun t _ => by rw [twoParamBishopCurvature_norm_real])
      (fun t _ => by
        have h1 : ψm t = twoParamBishopCurvature (κ₀ : ℂ) ((-α : ℝ) : ℂ) t := by simp [ψm]
        rw [h1, twoParamBishopCurvature_norm_real])
      (2 * Real.pi) ⟨by linarith [Real.pi_pos], le_rfl⟩).1
    refine h.congr (fun m => (twoParam_holoChen_eq κ₀ α m (2 * Real.pi)).1)
  have htr : floquetTrace (κ₀ : ℂ) (α : ℂ) =
      (∑' m, holoChenI ψ ψm m (2 * Real.pi)) + (∑' m, holoChenI ψm ψ m (2 * Real.pi)) := by
    simp [floquetTrace, twoParamMonodromy, Matrix.trace, ψ, ψm]
  rw [htr]
  have h1 : (∑' m, holoChenI ψ ψm m (2 * Real.pi)) = twoParamA κ₀ α (2 * Real.pi) := by
    unfold twoParamA
    congr 1; ext m; exact (twoParam_holoChen_eq κ₀ α m (2 * Real.pi)).1
  have h2 : (∑' m, holoChenI ψm ψ m (2 * Real.pi)) =
      starRingEnd ℂ (twoParamA κ₀ α (2 * Real.pi)) := by
    have hfun : (fun m => holoChenI ψm ψ m (2 * Real.pi)) =
        fun m => starRingEnd ℂ (chenI ψ m (2 * Real.pi)) := by
      ext m; exact (twoParam_holoChen_eq κ₀ α m (2 * Real.pi)).2
    rw [hfun]
    unfold twoParamA
    exact (Complex.conjCLE.toContinuousLinearMap.map_tsum hsum).symm
  rw [h1, h2, Complex.add_conj]

-- ============================================================================
-- 2. Characterization of `FrameClosureLocus` (`theorem4_frame_closure_locus_char`)
-- ============================================================================

/-- **Theorem 4 (Part 1, Frame-Closure Locus Characterization):**
    `p ∈ FrameClosureLocus ↔ 0 < p 0 ∧ (floquetTrace (p 0) (p 1) = 2 ∨ floquetTrace (p 0) (p 1) = -2)`. -/
theorem theorem4_frame_closure_locus_char (p : Fin 2 → ℝ) :
    p ∈ FrameClosureLocus ↔
      0 < p 0 ∧
        (floquetTrace (p 0 : ℂ) (p 1 : ℂ) = 2 ∨ floquetTrace (p 0 : ℂ) (p 1 : ℂ) = -2) := by
  set κ₀ := p 0
  set α := p 1
  constructor
  · rintro ⟨hκ, γ, F_FS, hFS, hFrame⟩
    refine ⟨hκ, ?_⟩
    set D := twoParamFamily κ₀ α hκ
    set B := frenetToBishopData D
    set F_B : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun s => F_FS s * bishopHolonomyMatrix (-bishopPhase D.τ s)
    have hBpsi : B.ψ = twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ) := by
      rw [frenetToBishopData_psi, complexBishopCurvature_twoParam]
    have hph2pi : bishopPhase D.τ (2 * Real.pi) = 0 := by
      change bishopPhase (twoParamFamily κ₀ α hκ).τ (2 * Real.pi) = 0
      rw [bishopPhase_twoParam, Real.sin_two_pi, mul_zero]
    have hθ : B.θ_B = 0 := by simpa [B, frenetToBishopData, bishopHolonomy, bishopPhase] using hph2pi
    have hk₁_cont : Continuous B.k₁ := by
      have : B.k₁ = fun s => κ₀ * Real.cos (2 * α * Real.sin s) := by
        ext s; rw [(frenetToBishopData_k1_k2 D s).1, bishopPhase_twoParam]; rfl
      rw [this]; fun_prop
    have hk₂_cont : Continuous B.k₂ := by
      have : B.k₂ = fun s => κ₀ * Real.sin (2 * α * Real.sin s) := by
        ext s; rw [(frenetToBishopData_k1_k2 D s).2, bishopPhase_twoParam]; rfl
      rw [this]; fun_prop
    have hBcar : IsBishopCaratheodorySolution B γ F_B :=
      isBishopCaratheodorySolution_of_classical B hk₁_cont hk₂_cont (gauge_frenet_to_bishop D hFS)
    have hScar : IsSpinorCaratheodorySolution (2 * Real.pi) B.ψ (twoParamA κ₀ α) (twoParamB κ₀ α) := by
      have h := theorem3_spinor_characterization_full.2.2.2.2.2.1 (2 * Real.pi) B
      rw [hBpsi] at h ⊢
      exact h
    have hHier := theorem3_spinor_characterization_full.2.2.2.1.2 (2 * Real.pi) B γ F_B
      (twoParamA κ₀ α) (twoParamB κ₀ α) hBcar hScar
    have hBframe : BishopFrameClosed F_B (2 * Real.pi) B.θ_B := by
      unfold BishopFrameClosed
      have h0 : F_B 0 = F_FS 0 := by simp [F_B, bishopPhase, bishopHolonomyMatrix_zero]
      have h2pi : F_B (2 * Real.pi) = F_FS (2 * Real.pi) := by
        simp [F_B, hph2pi, bishopHolonomyMatrix_zero]
      rw [h0, h2pi, hθ, bishopHolonomyMatrix_zero, Matrix.mul_one]
      exact hFrame
    obtain ⟨hb, ha2⟩ := hHier.2.1.mp hBframe
    have ha2' : (twoParamA κ₀ α (2 * Real.pi)) ^ 2 = 1 := by
      rw [hθ] at ha2
      simpa using ha2
    rcases sq_eq_one_iff.mp ha2' with ha1 | ha_neg1
    · left
      rw [floquetTrace_real_eq, ha1]
      norm_num
    · right
      rw [floquetTrace_real_eq, ha_neg1]
      norm_num
  · rintro ⟨hκ, htr⟩
    set D := twoParamFamily κ₀ α hκ
    set B := frenetToBishopData D
    set a := twoParamA κ₀ α
    set b := twoParamB κ₀ α
    have hS : IsSpinorSolution (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) a b := by
      have h := theorem3_chen_classical_frenet (2 * Real.pi) D
      rwa [complexBishopCurvature_twoParam] at h
    have hnorm : (a (2 * Real.pi)).re ^ 2 + (a (2 * Real.pi)).im ^ 2 +
        (b (2 * Real.pi)).re ^ 2 + (b (2 * Real.pi)).im ^ 2 = 1 :=
      normSq_add_eq_one_of_isSU2 (hS.2.2.1 (2 * Real.pi))
    have hare : (a (2 * Real.pi)).re = 1 ∨ (a (2 * Real.pi)).re = -1 := by
      rw [floquetTrace_real_eq] at htr
      rcases htr with h2 | hm2
      · left
        have hre := congrArg Complex.re h2
        simp at hre; linarith
      · right
        have hre := congrArg Complex.re hm2
        simp at hre; linarith
    have hare_sq : (a (2 * Real.pi)).re ^ 2 = 1 := by
      rcases hare with h | h <;> rw [h] <;> norm_num
    have haim : (a (2 * Real.pi)).im = 0 := by
      nlinarith [sq_nonneg (a (2 * Real.pi)).im, sq_nonneg (b (2 * Real.pi)).re,
        sq_nonneg (b (2 * Real.pi)).im]
    have hbre : (b (2 * Real.pi)).re = 0 := by
      nlinarith [sq_nonneg (a (2 * Real.pi)).im, sq_nonneg (b (2 * Real.pi)).re,
        sq_nonneg (b (2 * Real.pi)).im]
    have hbim : (b (2 * Real.pi)).im = 0 := by
      nlinarith [sq_nonneg (a (2 * Real.pi)).im, sq_nonneg (b (2 * Real.pi)).re,
        sq_nonneg (b (2 * Real.pi)).im]
    have hb0 : b (2 * Real.pi) = 0 := Complex.ext hbre hbim
    have ha_pm : a (2 * Real.pi) = 1 ∨ a (2 * Real.pi) = -1 := by
      rcases hare with h | h
      · left; exact Complex.ext h (by simpa using haim)
      · right; exact Complex.ext h (by simpa using haim)
    set F_B : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s => DG26.ProofT3Equiv.spinorToSO3 (a s) (b s)
    set F_FS : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun s => F_B s * bishopHolonomyMatrix (bishopPhase D.τ s)
    set γ : ℝ → Fin 3 → ℝ := fun s i => ∫ t in (0 : ℝ)..s, F_B t i 0
    have hFB_deriv : ∀ s, HasDerivAt F_B (F_B s * bishopMatrix (B.k₁ s) (B.k₂ s)) s := by
      intro s
      have hpsi : complexCurvature B.k₁ B.k₂ s = twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ) s := by
        change B.ψ s = _; rw [frenetToBishopData_psi, complexBishopCurvature_twoParam]
      exact hasDerivAt_spinorToSO3
        (by rw [hpsi]; exact hS.2.2.2.1 s)
        (by rw [hpsi]; exact hS.2.2.2.2 s)
    have hFB_cont : Continuous F_B := continuous_pi fun i => continuous_pi fun j =>
      Differentiable.continuous (fun t => (hasDerivAt_matrix_entry (hFB_deriv t) i j).differentiableAt)
    have hBsol : IsBishopSolution B γ F_B := by
      refine ⟨?_, by ext i; simp [γ], fun s => isSO3_spinorToSO3 (hS.2.2.1 s), hFB_deriv, ?_⟩
      · simp only [F_B, hS.1, hS.2.1]
        ext i j; fin_cases i <;> fin_cases j <;> simp [DG26.ProofT3Equiv.spinorToSO3]
      · intro s i
        exact intervalIntegral.integral_hasDerivAt_right
          (((continuous_apply 0).comp ((continuous_apply i).comp hFB_cont)).intervalIntegrable 0 s)
          (((continuous_apply 0).comp ((continuous_apply i).comp hFB_cont)).stronglyMeasurableAtFilter _ _)
          (((continuous_apply 0).comp ((continuous_apply i).comp hFB_cont)).continuousAt)
    have hFS : IsFrenetSolution D γ F_FS := gauge_bishop_to_frenet D hBsol
    have hFrame : FrameClosed F_FS (2 * Real.pi) := by
      unfold FrameClosed
      rw [hFS.1]
      have hph2pi : bishopPhase D.τ (2 * Real.pi) = 0 := by
        change bishopPhase (twoParamFamily κ₀ α hκ).τ (2 * Real.pi) = 0
        rw [bishopPhase_twoParam, Real.sin_two_pi, mul_zero]
      simp only [F_FS, F_B, hph2pi, bishopHolonomyMatrix_zero, Matrix.mul_one, hb0]
      rcases ha_pm with h | h <;> rw [h] <;>
        (ext i j; fin_cases i <;> fin_cases j <;> simp [DG26.ProofT3Equiv.spinorToSO3])
    exact ⟨hκ, γ, F_FS, hFS, hFrame⟩

-- ============================================================================
-- 3. Spinor ODE Uniqueness, Symmetries & Axis Formula for `b(π)`
-- ============================================================================

/-- Uniqueness of the `SU(2)` spinor ODE on `ℝ` via exact constancy of `|da|² + |db|²`. -/
private lemma spinor_ode_unique {ψ : ℝ → ℂ} {a₁ b₁ a₂ b₂ : ℝ → ℂ} {s₀ : ℝ}
    (ha₁ : ∀ s, HasDerivAt a₁ (-(1 / 2 : ℂ) * ψ s * starRingEnd ℂ (b₁ s)) s)
    (hb₁ : ∀ s, HasDerivAt b₁ ((1 / 2 : ℂ) * ψ s * starRingEnd ℂ (a₁ s)) s)
    (ha₂ : ∀ s, HasDerivAt a₂ (-(1 / 2 : ℂ) * ψ s * starRingEnd ℂ (b₂ s)) s)
    (hb₂ : ∀ s, HasDerivAt b₂ ((1 / 2 : ℂ) * ψ s * starRingEnd ℂ (a₂ s)) s)
    (h0a : a₁ s₀ = a₂ s₀) (h0b : b₁ s₀ = b₂ s₀) :
    ∀ s, a₁ s = a₂ s ∧ b₁ s = b₂ s := by
  set da : ℝ → ℂ := fun s => a₁ s - a₂ s
  set db : ℝ → ℂ := fun s => b₁ s - b₂ s
  set E : ℝ → ℝ := fun s => ‖da s‖ ^ 2 + ‖db s‖ ^ 2
  have hE_deriv : ∀ s, HasDerivAt E 0 s := by
    intro s
    have hda : HasDerivAt da (-(1 / 2 : ℂ) * ψ s * starRingEnd ℂ (db s)) s := by
      convert (ha₁ s).sub (ha₂ s) using 1; simp only [db, map_sub]; ring
    have hdb : HasDerivAt db ((1 / 2 : ℂ) * ψ s * starRingEnd ℂ (da s)) s := by
      convert (hb₁ s).sub (hb₂ s) using 1; simp only [da, map_sub]; ring
    convert hda.norm_sq.add hdb.norm_sq using 1
    simp [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hE_const : ∀ s, E s = E s₀ :=
    fun s => is_const_of_deriv_eq_zero (fun t => (hE_deriv t).differentiableAt)
      (fun t => (hE_deriv t).deriv) s s₀
  have hE0 : E s₀ = 0 := by simp [E, da, db, h0a, h0b]
  intro s
  have hEs : ‖da s‖ ^ 2 + ‖db s‖ ^ 2 = 0 := by simpa [E, hE0] using hE_const s
  have hda0 : da s = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖da s‖, sq_nonneg ‖db s‖])
  have hdb0 : db s = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖da s‖, sq_nonneg ‖db s‖])
  exact ⟨sub_eq_zero.mp hda0, sub_eq_zero.mp hdb0⟩

/-- Symmetry at `s = π`: since `ψ(π - s) = ψ(s)`, `a(π)` is real (`(a π).im = 0`). -/
private lemma twoParamA_pi_im_eq_zero (κ₀ α : ℝ) (hκ : 0 < κ₀) :
    (twoParamA κ₀ α Real.pi).im = 0 := by
  set ψ := twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)
  set a := twoParamA κ₀ α
  set b := twoParamB κ₀ α
  have hS : IsSpinorSolution ψ a b := by
    have h := theorem3_chen_classical_frenet (2 * Real.pi) (twoParamFamily κ₀ α hκ)
    rwa [complexBishopCurvature_twoParam] at h
  have hψ_sym : ∀ s, ψ (Real.pi - s) = ψ s := by
    intro s; simp [ψ, twoParamBishopCurvature, Real.sin_pi_sub]
  set a₁ : ℝ → ℂ := fun s => starRingEnd ℂ (b Real.pi) * b (Real.pi - s) +
    starRingEnd ℂ (a Real.pi) * a (Real.pi - s)
  set b₁ : ℝ → ℂ := fun s => -a Real.pi * b (Real.pi - s) + b Real.pi * a (Real.pi - s)
  have hsub : ∀ s, HasDerivAt (fun t : ℝ => Real.pi - t) (-1 : ℝ) s := fun s => by
    simpa using (hasDerivAt_const s Real.pi).sub (hasDerivAt_id s)
  have ha₁ : ∀ s, HasDerivAt a₁ (-(1 / 2 : ℂ) * ψ s * starRingEnd ℂ (b₁ s)) s := by
    intro s
    have hbr := (hS.2.2.2.2 (Real.pi - s)).scomp s (hsub s)
    have har := (hS.2.2.2.1 (Real.pi - s)).scomp s (hsub s)
    convert (hbr.const_mul (starRingEnd ℂ (b Real.pi))).add
      (har.const_mul (starRingEnd ℂ (a Real.pi))) using 1
    simp only [b₁, hψ_sym s, map_add, map_mul, map_neg, Complex.conj_conj,
      Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one]
    ring
  have hb₁ : ∀ s, HasDerivAt b₁ ((1 / 2 : ℂ) * ψ s * starRingEnd ℂ (a₁ s)) s := by
    intro s
    have hbr := (hS.2.2.2.2 (Real.pi - s)).scomp s (hsub s)
    have har := (hS.2.2.2.1 (Real.pi - s)).scomp s (hsub s)
    convert (hbr.const_mul (-a Real.pi)).add (har.const_mul (b Real.pi)) using 1
    simp only [a₁, hψ_sym s, map_add, map_mul, Complex.conj_conj,
      Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one]
    ring
  have hnorm : starRingEnd ℂ (b Real.pi) * b Real.pi + starRingEnd ℂ (a Real.pi) * a Real.pi = 1 := by
    have hn := normSq_add_eq_one_of_isSU2 (hS.2.2.1 Real.pi)
    rw [mul_comm _ (b Real.pi), mul_comm _ (a Real.pi), Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add]
    exact_mod_cast (show Complex.normSq (b Real.pi) + Complex.normSq (a Real.pi) = 1 by
      simp only [Complex.normSq_apply]; nlinarith)
  have h0a : a 0 = a₁ 0 := by simp [a₁, hS.1, hnorm]
  have h0b : b 0 = b₁ 0 := by simp [b₁, hS.2.1]; ring
  have heq := (spinor_ode_unique hS.2.2.2.1 hS.2.2.2.2 ha₁ hb₁ h0a h0b Real.pi).1
  have hpi : a Real.pi = starRingEnd ℂ (a Real.pi) := by
    simpa [a₁, sub_self, hS.1, hS.2.1] using heq
  have him := congrArg Complex.im hpi
  simp at him
  linarith

/-- Symmetry at `s = 2π`: since `ψ(2π - s) = conj(ψ(s))`, `a(2π) = a(π)² - conj(b(π))²`. -/
private lemma twoParamA_two_pi_eq (κ₀ α : ℝ) (hκ : 0 < κ₀) :
    twoParamA κ₀ α (2 * Real.pi) =
      (twoParamA κ₀ α Real.pi) ^ 2 - (starRingEnd ℂ (twoParamB κ₀ α Real.pi)) ^ 2 := by
  set ψ := twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)
  set a := twoParamA κ₀ α
  set b := twoParamB κ₀ α
  have hS : IsSpinorSolution ψ a b := by
    have h := theorem3_chen_classical_frenet (2 * Real.pi) (twoParamFamily κ₀ α hκ)
    rwa [complexBishopCurvature_twoParam] at h
  have hψ_sym : ∀ s, starRingEnd ℂ (ψ (2 * Real.pi - s)) = ψ s := by
    intro s
    rw [twoParamBishopCurvature_conj]
    simp [ψ, twoParamBishopCurvature, Real.sin_two_pi_sub]
  set f : ℝ → ℂ := fun s => starRingEnd ℂ (a (2 * Real.pi - s))
  set g : ℝ → ℂ := fun s => -starRingEnd ℂ (b (2 * Real.pi - s))
  have hsub : ∀ s, HasDerivAt (fun t : ℝ => 2 * Real.pi - t) (-1 : ℝ) s := fun s => by
    simpa using (hasDerivAt_const s (2 * Real.pi)).sub (hasDerivAt_id s)
  have hf : ∀ s, HasDerivAt f (-(1 / 2 : ℂ) * ψ s * starRingEnd ℂ (g s)) s := by
    intro s
    have har := (hS.2.2.2.1 (2 * Real.pi - s)).scomp s (hsub s)
    have hcar := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s har
    convert hcar using 1
    simp only [g, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_neg, map_mul,
      Complex.conj_conj, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one,
      map_div₀, map_one, map_ofNat, hψ_sym s]
    ring
  have hg : ∀ s, HasDerivAt g ((1 / 2 : ℂ) * ψ s * starRingEnd ℂ (f s)) s := by
    intro s
    have hbr := (hS.2.2.2.2 (2 * Real.pi - s)).scomp s (hsub s)
    have hcbr := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hbr).neg
    convert hcbr using 1
    simp only [f, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_neg, map_mul,
      Complex.conj_conj, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one,
      map_div₀, map_one, map_ofNat, hψ_sym s]
    ring
  set c : ℂ := (a Real.pi) ^ 2 - (starRingEnd ℂ (b Real.pi)) ^ 2
  set d : ℂ := b Real.pi * a Real.pi + starRingEnd ℂ (a Real.pi) * starRingEnd ℂ (b Real.pi)
  set a₂ : ℝ → ℂ := fun s => c * f s - starRingEnd ℂ d * g s
  set b₂ : ℝ → ℂ := fun s => d * f s + starRingEnd ℂ c * g s
  have ha₂ : ∀ s, HasDerivAt a₂ (-(1 / 2 : ℂ) * ψ s * starRingEnd ℂ (b₂ s)) s := by
    intro s
    convert ((hf s).const_mul c).sub ((hg s).const_mul (starRingEnd ℂ d)) using 1
    simp only [b₂, map_add, map_mul, Complex.conj_conj]
    ring
  have hb₂ : ∀ s, HasDerivAt b₂ ((1 / 2 : ℂ) * ψ s * starRingEnd ℂ (a₂ s)) s := by
    intro s
    convert ((hf s).const_mul d).add ((hg s).const_mul (starRingEnd ℂ c)) using 1
    simp only [a₂, map_sub, map_mul, Complex.conj_conj]
    ring
  have hnorm : a Real.pi * starRingEnd ℂ (a Real.pi) + b Real.pi * starRingEnd ℂ (b Real.pi) = 1 := by
    have hn := normSq_add_eq_one_of_isSU2 (hS.2.2.1 Real.pi)
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add]
    exact_mod_cast (show Complex.normSq (a Real.pi) + Complex.normSq (b Real.pi) = 1 by
      simp only [Complex.normSq_apply]; nlinarith)
  have h2pi_sub : 2 * Real.pi - Real.pi = Real.pi := by ring
  have hpa : a Real.pi = a₂ Real.pi := by
    simp only [a₂, f, g, h2pi_sub, c, d, map_add, map_mul, Complex.conj_conj]
    linear_combination -a Real.pi * hnorm
  have hpb : b Real.pi = b₂ Real.pi := by
    simp only [b₂, f, g, h2pi_sub, c, d, map_sub, map_pow, Complex.conj_conj]
    linear_combination -b Real.pi * hnorm
  have heq := (spinor_ode_unique hS.2.2.2.1 hS.2.2.2.2 ha₂ hb₂ hpa hpb (2 * Real.pi)).1
  simpa [a₂, f, g, sub_self, hS.1, hS.2.1] using heq

/-- Exact Floquet trace identity on `ℝ_{>0} × ℝ`:
    `floquetTrace κ₀ α = 2 - 4 * (Re b(π; κ₀, α))²`. -/
lemma floquetTrace_eq_two_sub_four_sq (κ₀ α : ℝ) (hκ : 0 < κ₀) :
    floquetTrace (κ₀ : ℂ) (α : ℂ) = ((2 - 4 * (twoParamB κ₀ α Real.pi).re ^ 2 : ℝ) : ℂ) := by
  have hS : IsSpinorSolution (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ))
      (twoParamA κ₀ α) (twoParamB κ₀ α) := by
    have h := theorem3_chen_classical_frenet (2 * Real.pi) (twoParamFamily κ₀ α hκ)
    rwa [complexBishopCurvature_twoParam] at h
  have hnorm : (twoParamA κ₀ α Real.pi).re ^ 2 + (twoParamA κ₀ α Real.pi).im ^ 2 +
      (twoParamB κ₀ α Real.pi).re ^ 2 + (twoParamB κ₀ α Real.pi).im ^ 2 = 1 :=
    normSq_add_eq_one_of_isSU2 (hS.2.2.1 Real.pi)
  have haim := twoParamA_pi_im_eq_zero κ₀ α hκ
  have h2pi := twoParamA_two_pi_eq κ₀ α hκ
  rw [floquetTrace_real_eq, h2pi]
  congr 1
  simp only [Complex.sub_re, sq, Complex.mul_re, Complex.conj_re, Complex.conj_im, haim]
  nlinarith

/-- Axis evaluation at `α = 0`: `twoParamB κ₀ 0 π = sin(κ₀ π / 2)` for `κ₀ > 0`. -/
private lemma twoParamB_alpha_zero_pi (κ₀ : ℝ) (hκ : 0 < κ₀) :
    (twoParamB κ₀ 0 Real.pi).re = Real.sin (κ₀ * Real.pi / 2) := by
  have hS : IsSpinorSolution (twoParamBishopCurvature (κ₀ : ℂ) (0 : ℂ))
      (twoParamA κ₀ 0) (twoParamB κ₀ 0) := by
    have h := theorem3_chen_classical_frenet (2 * Real.pi) (twoParamFamily κ₀ 0 hκ)
    rwa [complexBishopCurvature_twoParam] at h
  have hψ : ∀ s, twoParamBishopCurvature (κ₀ : ℂ) (0 : ℂ) s = (κ₀ : ℂ) := fun s => by
    simp [twoParamBishopCurvature]
  set a₀ : ℝ → ℂ := fun s => ((Real.cos (κ₀ * s / 2) : ℝ) : ℂ)
  set b₀ : ℝ → ℂ := fun s => ((Real.sin (κ₀ * s / 2) : ℝ) : ℂ)
  have ha₀ : ∀ s, HasDerivAt a₀
      (-(1 / 2 : ℂ) * twoParamBishopCurvature (κ₀ : ℂ) (0 : ℂ) s * starRingEnd ℂ (b₀ s)) s := by
    intro s
    have hlin : HasDerivAt (fun t : ℝ => κ₀ * t / 2) (κ₀ / 2) s := by
      simpa using ((hasDerivAt_id s).const_mul κ₀).div_const 2
    have hcos := (Real.hasDerivAt_cos (κ₀ * s / 2)).comp s hlin
    have hof := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hcos
    convert hof using 1
    simp only [hψ s, b₀, Complex.conj_ofReal, Complex.ofRealCLM_apply]
    push_cast
    ring
  have hb₀ : ∀ s, HasDerivAt b₀
      ((1 / 2 : ℂ) * twoParamBishopCurvature (κ₀ : ℂ) (0 : ℂ) s * starRingEnd ℂ (a₀ s)) s := by
    intro s
    have hlin : HasDerivAt (fun t : ℝ => κ₀ * t / 2) (κ₀ / 2) s := by
      simpa using ((hasDerivAt_id s).const_mul κ₀).div_const 2
    have hsin := (Real.hasDerivAt_sin (κ₀ * s / 2)).comp s hlin
    have hof := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hsin
    convert hof using 1
    simp only [hψ s, a₀, Complex.conj_ofReal, Complex.ofRealCLM_apply]
    push_cast
    ring
  have h0a : twoParamA κ₀ 0 0 = a₀ 0 := by simp [a₀, hS.1]
  have h0b : twoParamB κ₀ 0 0 = b₀ 0 := by simp [b₀, hS.2.1]
  have heq := (spinor_ode_unique hS.2.2.2.1 hS.2.2.2.2 ha₀ hb₀ h0a h0b Real.pi).2
  rw [heq]
  exact Complex.ofReal_re _

-- ============================================================================
-- 4. Joint Continuity of `(κ₀, α) ↦ (twoParamB κ₀ α π).re`
-- ============================================================================

private lemma continuous_chen_twoParam :
    ∀ m : ℕ,
      Continuous (fun q : (ℝ × ℝ) × ℝ =>
        chenI (twoParamBishopCurvature (q.1.1 : ℂ) (q.1.2 : ℂ)) m q.2) ∧
      Continuous (fun q : (ℝ × ℝ) × ℝ =>
        chenJ (twoParamBishopCurvature (q.1.1 : ℂ) (q.1.2 : ℂ)) m q.2)
  | 0 => by
    have hψ : Continuous (Function.uncurry fun (p : ℝ × ℝ) (t : ℝ) =>
        twoParamBishopCurvature (p.1 : ℂ) (p.2 : ℂ) t) := by
      unfold Function.uncurry twoParamBishopCurvature; fun_prop
    constructor
    · exact continuous_const
    · exact continuous_const.mul (intervalIntegral.continuous_parametric_primitive_of_continuous hψ)
  | m + 1 => by
    obtain ⟨_, hJ⟩ := continuous_chen_twoParam m
    have hψ : Continuous (fun q : (ℝ × ℝ) × ℝ =>
        twoParamBishopCurvature (q.1.1 : ℂ) (q.1.2 : ℂ) q.2) := by
      unfold twoParamBishopCurvature; fun_prop
    have hI : Continuous (fun q : (ℝ × ℝ) × ℝ =>
        chenI (twoParamBishopCurvature (q.1.1 : ℂ) (q.1.2 : ℂ)) (m + 1) q.2) := by
      have hG : Continuous (Function.uncurry fun (p : ℝ × ℝ) (t : ℝ) =>
          twoParamBishopCurvature (p.1 : ℂ) (p.2 : ℂ) t *
            starRingEnd ℂ (chenJ (twoParamBishopCurvature (p.1 : ℂ) (p.2 : ℂ)) m t)) :=
        hψ.mul (Complex.continuous_conj.comp hJ)
      exact continuous_const.mul (intervalIntegral.continuous_parametric_primitive_of_continuous hG)
    refine ⟨hI, ?_⟩
    have hG : Continuous (Function.uncurry fun (p : ℝ × ℝ) (t : ℝ) =>
        twoParamBishopCurvature (p.1 : ℂ) (p.2 : ℂ) t *
          starRingEnd ℂ (chenI (twoParamBishopCurvature (p.1 : ℂ) (p.2 : ℂ)) (m + 1) t)) :=
      hψ.mul (Complex.continuous_conj.comp hI)
    exact continuous_const.mul (intervalIntegral.continuous_parametric_primitive_of_continuous hG)

/-- Joint continuity of `(κ₀, α) ↦ (twoParamB κ₀ α π).re` on `ℝ × ℝ`. -/
private lemma continuous_twoParamB_pi_re :
    Continuous (fun p : ℝ × ℝ => (twoParamB p.1 p.2 Real.pi).re) := by
  refine Complex.continuous_re.comp ?_
  rw [continuous_iff_continuousAt]
  intro p₀
  set R : ℝ := |p₀.1| + 1
  have hR : 0 ≤ R := by positivity
  set S : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.univ
  have hmem : S ∈ nhds p₀ := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod
      (Icc_mem_nhds (by linarith [neg_abs_le p₀.1]) (by linarith [le_abs_self p₀.1]))
      Filter.univ_mem
  have hu : Summable (fun m : ℕ => (R * Real.pi / 2) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) :=
    (NormedSpace.expSeries_div_hasSum_exp ℝ (R * Real.pi / 2)).summable.comp_injective
      (fun a b h => by omega)
  have hcontOn : ContinuousOn (fun p : ℝ × ℝ => twoParamB p.1 p.2 Real.pi) S := by
    refine continuousOn_tsum
      (fun m => ((continuous_chen_twoParam m).2.comp (continuous_id.prodMk continuous_const)).continuousOn)
      hu (fun m p hp => ?_)
    have hp1 : |p.1| ≤ R := abs_le.mpr hp.1
    set ψ := twoParamBishopCurvature (p.1 : ℂ) (p.2 : ℂ)
    set ψm := twoParamBishopCurvature (p.1 : ℂ) (-(p.2 : ℂ))
    have hψ_cont : Continuous ψ := twoParamBishopCurvature_continuous (p.1 : ℂ) (p.2 : ℂ)
    have hψm_cont : Continuous ψm := twoParamBishopCurvature_continuous (p.1 : ℂ) (-(p.2 : ℂ))
    have hψm_eq : ψm = fun t => starRingEnd ℂ (ψ t) := by
      ext t; exact (twoParamBishopCurvature_conj p.1 p.2 t).symm
    have hJeq : ‖chenJ ψ m Real.pi‖ = ‖holoChenJ ψ ψm m Real.pi‖ := by
      rw [hψm_eq, (holoChen_eq_chen_of_conj hψ_cont m Real.pi).2, Complex.norm_conj]
    rw [hJeq]
    exact (DG26.ProofT4Axis.holoChen_norm_bound ψ ψm R hR
      (fun t _ => by rw [twoParamBishopCurvature_norm_real]; exact hp1)
      (fun t _ => by
        have h1 : ψm t = twoParamBishopCurvature (p.1 : ℂ) ((-p.2 : ℝ) : ℂ) t := by simp [ψm]
        rw [h1, twoParamBishopCurvature_norm_real]; exact hp1)
      m Real.pi ⟨le_of_lt Real.pi_pos, by linarith [Real.pi_pos]⟩).2
  exact hcontOn.continuousAt hmem

-- ============================================================================
-- 5. Zariski-Density (`theorem4_zariski_dense`) and Non-Algebraicity (`theorem4_non_algebraic`)
-- ============================================================================

private lemma sin_four_mul_add_one (k : ℕ) :
    Real.sin (((4 * (k : ℝ) + 1) * Real.pi) / 2) = 1 := by
  have h : ((4 * (k : ℝ) + 1) * Real.pi) / 2 = Real.pi / 2 + (k : ℕ) * (2 * Real.pi) := by ring
  rw [h, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]

private lemma sin_four_mul_add_three (k : ℕ) :
    Real.sin (((4 * (k : ℝ) + 3) * Real.pi) / 2) = -1 := by
  have h : ((4 * (k : ℝ) + 3) * Real.pi) / 2 =
      Real.pi / 2 + Real.pi + (k : ℕ) * (2 * Real.pi) := by ring
  rw [h, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]

/-- **Theorem 4 (Part 3a, Zariski-Density of `FrameClosureLocus`):**
    Any real polynomial `P ∈ ℝ[κ₀, α]` vanishing on `FrameClosureLocus` is identically `0`. -/
theorem theorem4_zariski_dense (P : MvPolynomial (Fin 2) ℝ)
    (hP : ∀ p ∈ FrameClosureLocus, MvPolynomial.eval p P = 0) :
    P = 0 := by
  set Q : Polynomial (MvPolynomial (Fin 1) ℝ) := MvPolynomial.finSuccEquiv ℝ 1 P
  set d : ℕ := Q.natDegree
  set g : ℝ → ℝ → ℝ := fun κ₀ α => (twoParamB κ₀ α Real.pi).re
  have hg_cont : Continuous (fun p : ℝ × ℝ => g p.1 p.2) := continuous_twoParamB_pi_re
  have hδ_k : ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ α : ℝ, |α| < δ →
      0 < g (4 * (k : ℝ) + 1) α ∧ g (4 * (k : ℝ) + 3) α < 0 := by
    intro k
    have hpos : 0 < g (4 * (k : ℝ) + 1) 0 := by
      dsimp only [g]
      rw [twoParamB_alpha_zero_pi _ (by positivity), sin_four_mul_add_one k]
      norm_num
    have hneg : g (4 * (k : ℝ) + 3) 0 < 0 := by
      dsimp only [g]
      rw [twoParamB_alpha_zero_pi _ (by positivity), sin_four_mul_add_three k]
      norm_num
    have hc1 : Continuous (fun α : ℝ => g (4 * (k : ℝ) + 1) α) :=
      hg_cont.comp (continuous_const.prodMk continuous_id)
    have hc2 : Continuous (fun α : ℝ => g (4 * (k : ℝ) + 3) α) :=
      hg_cont.comp (continuous_const.prodMk continuous_id)
    have h1 : ∀ᶠ α in nhds (0 : ℝ), 0 < g (4 * (k : ℝ) + 1) α :=
      hc1.continuousAt.eventually (Ioi_mem_nhds hpos)
    have h2 : ∀ᶠ α in nhds (0 : ℝ), g (4 * (k : ℝ) + 3) α < 0 :=
      hc2.continuousAt.eventually (Iio_mem_nhds hneg)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
    refine ⟨δ, hδ_pos, fun α hα => hδ (by simpa [Real.dist_eq] using hα)⟩
  choose δf hδf_pos hδf using hδ_k
  set δ : ℝ := (Finset.range (d + 1)).inf' (Finset.nonempty_range_succ) δf
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr (fun k _ => hδf_pos k)
  have hQ_alpha_zero : ∀ α : ℝ, |α| < δ →
      Q.map (MvPolynomial.eval (fun _ : Fin 1 => α)) = 0 := by
    intro α hα
    set Rα : Polynomial ℝ := Q.map (MvPolynomial.eval (fun _ : Fin 1 => α))
    have hroot_k : ∀ k ∈ Finset.range (d + 1),
        ∃ κ : ℝ, κ ∈ Set.Icc (4 * (k : ℝ) + 1) (4 * (k : ℝ) + 3) ∧ Rα.eval κ = 0 := by
      intro k hk
      have hαk : |α| < δf k := lt_of_lt_of_le hα (Finset.inf'_le δf hk)
      obtain ⟨hpos, hneg⟩ := hδf k α hαk
      have hc : ContinuousOn (fun κ : ℝ => g κ α) (Set.Icc (4 * (k : ℝ) + 1) (4 * (k : ℝ) + 3)) :=
        (hg_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
      have h0mem : (0 : ℝ) ∈ Set.Icc (g (4 * (k : ℝ) + 3) α) (g (4 * (k : ℝ) + 1) α) :=
        ⟨le_of_lt hneg, le_of_lt hpos⟩
      obtain ⟨κ, hκ_mem, hκ_zero⟩ := intermediate_value_Icc' (by linarith) hc h0mem
      have hκ_pos : 0 < κ := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith [hκ_mem.1]
      have hmem_locus : ![κ, α] ∈ FrameClosureLocus := by
        rw [theorem4_frame_closure_locus_char]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        refine ⟨hκ_pos, Or.inl ?_⟩
        rw [floquetTrace_eq_two_sub_four_sq κ α hκ_pos]
        dsimp only [g] at hκ_zero
        rw [hκ_zero]
        norm_num
      have hP0 : MvPolynomial.eval ![κ, α] P = 0 := hP ![κ, α] hmem_locus
      have hR0 : Rα.eval κ = MvPolynomial.eval ![κ, α] P := by
        dsimp only [Rα, Q]
        have hvec : (Fin.cons κ (fun _ : Fin 1 => α) : Fin 2 → ℝ) = ![κ, α] := by
          ext i; fin_cases i <;> rfl
        rw [← MvPolynomial.eval_eq_eval_mv_eval', hvec]
      exact ⟨κ, hκ_mem, by rw [hR0, hP0]⟩
    by_contra hR_ne
    have hroots_card : Rα.roots.toFinset.card ≤ d := by
      calc Rα.roots.toFinset.card
          ≤ Rα.roots.card := Multiset.toFinset_card_le _
        _ ≤ Rα.natDegree := Polynomial.card_roots' Rα
        _ ≤ d := Polynomial.natDegree_map_le
    choose κf hκf_mem hκf_eval using fun k : Fin (d + 1) =>
      hroot_k k.1 (Finset.mem_range.mpr k.2)
    have hκf_inj : Function.Injective κf := by
      intro i j hij
      by_contra hne
      wlog hlt : i.1 < j.1 generalizing i j
      · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hne).symm)
      have h1 : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
      linarith [(hκf_mem i).2, (hκf_mem j).1]
    have hsub : Finset.image κf Finset.univ ⊆ Rα.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot.def]
      exact hκf_eval i
    have hcard_ge : d + 1 ≤ Rα.roots.toFinset.card := by
      calc d + 1 = (Finset.univ : Finset (Fin (d + 1))).card := by simp
        _ = (Finset.image κf Finset.univ).card := (Finset.card_image_of_injective _ hκf_inj).symm
        _ ≤ Rα.roots.toFinset.card := Finset.card_le_card hsub
    omega
  have hQ_zero : Q = 0 := by
    apply Polynomial.ext
    intro j
    simp only [Polynomial.coeff_zero]
    set c : MvPolynomial (Fin 1) ℝ := Q.coeff j
    set r : Polynomial ℝ := (MvPolynomial.finSuccEquiv ℝ 0 c).map
      (MvPolynomial.eval (Fin.elim0 : Fin 0 → ℝ))
    have hr_eval : ∀ α : ℝ, r.eval α = MvPolynomial.eval (fun _ : Fin 1 => α) c := by
      intro α
      dsimp only [r]
      have hvec : (Fin.cons α (Fin.elim0 : Fin 0 → ℝ) : Fin 1 → ℝ) = (fun _ : Fin 1 => α) := by
        ext i; fin_cases i; rfl
      rw [← MvPolynomial.eval_eq_eval_mv_eval', hvec]
    have hr_zero_on : ∀ α ∈ Set.Ioo (-δ) δ, r.eval α = 0 := by
      intro α hα
      rw [hr_eval α]
      have hα_abs : |α| < δ := abs_lt.mpr hα
      have hq := congrArg (fun p : Polynomial ℝ => p.coeff j) (hQ_alpha_zero α hα_abs)
      simpa [Polynomial.coeff_map] using hq
    have hr_zero : r = 0 :=
      Polynomial.eq_zero_of_infinite_isRoot r
        ((Set.Ioo_infinite (by linarith)).mono fun α hα => hr_zero_on α hα)
    have hmap_inj : Function.Injective (MvPolynomial.eval (Fin.elim0 : Fin 0 → ℝ)) := by
      have heq : (MvPolynomial.eval (Fin.elim0 : Fin 0 → ℝ) : MvPolynomial (Fin 0) ℝ → ℝ) =
          MvPolynomial.isEmptyRingEquiv ℝ (Fin 0) := by
        ext p
        rw [Subsingleton.elim (Fin.elim0 : Fin 0 → ℝ) isEmptyElim]
        rfl
      rw [heq]
      exact (MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)).injective
    have hc0 : MvPolynomial.finSuccEquiv ℝ 0 c = 0 :=
      Polynomial.map_injective _ hmap_inj (by simpa [r] using hr_zero)
    exact (MvPolynomial.finSuccEquiv ℝ 0).injective (by simpa using hc0)
  exact (MvPolynomial.finSuccEquiv ℝ 1).injective (by simpa [Q] using hQ_zero)

/-- **Theorem 4 (Part 3b, Global Non-Algebraicity of `FrameClosureLocus`):**
    `FrameClosureLocus` is not the zero locus in `ℝ_{>0} × ℝ` of any finite system of real
    polynomials. -/
theorem theorem4_non_algebraic :
    ¬ ∃ S : Finset (MvPolynomial (Fin 2) ℝ),
      FrameClosureLocus = {p | 0 < p 0 ∧ ∀ P ∈ S, MvPolynomial.eval p P = 0} := by
  rintro ⟨S, hS⟩
  have hall_zero : ∀ P ∈ S, P = 0 := by
    intro P hP
    refine theorem4_zariski_dense P (fun p hp => ?_)
    rw [hS] at hp
    exact hp.2 P hP
  have hmem : ![(1 / 2 : ℝ), 0] ∈ FrameClosureLocus := by
    rw [hS]
    refine ⟨by norm_num, fun P hP => by rw [hall_zero P hP]; simp⟩
  have hchar := (theorem4_frame_closure_locus_char ![(1 / 2 : ℝ), 0]).mp hmem
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hchar
  have htr : floquetTrace ((1 / 2 : ℝ) : ℂ) ((0 : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_zero, DG26.ProofT4Axis.theorem4_axis_alpha_zero]
    have harg : (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 := by
      push_cast; ring
    rw [harg, Complex.cos_pi_div_two, mul_zero]
  rcases hchar.2 with h2 | hm2
  · rw [htr] at h2; norm_num at h2
  · rw [htr] at hm2; norm_num at hm2


end DG26.ProofT4Locus
