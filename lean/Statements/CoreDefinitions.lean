import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

open Matrix MeasureTheory

namespace DG26.TheoremStatements

/-!
# Core Definitions for the Six Theorems on the Closed Curve Problem in R^3

This file defines the shared geometric, analytic, and spinorial structures used across
the six separate theorem statement files (`Statements/Statement_T1.lean` through
`Statements/Statement_T6.lean`). It does **not** formulate the general open Closed Curve
Problem in Lean 4.

References:
- W. Fenchel (1929), Math. Ann. 101, 238–252.
- R. L. Bishop (1975), Amer. Math. Monthly 82(3), 246–251.
- J. J. Kovacic (1986), J. Symb. Comput. 2(1), 3–43.
- P. G. Grinevich & M. U. Schmidt (1997), arXiv:dg-ga/9703020.
- S. Blanes, F. Casas, J. A. Oteo & J. Ros (2009), Phys. Rep. 470(5–6), 151–238.
-/

-- ============================================================================
-- 1. Curvature-Torsion Data, Bishop Curvature Data & Lie Group Predicates
-- ============================================================================

/-- Smooth `L`-periodic curvature and torsion data `(κ, τ)` with strictly positive curvature
    `κ(s) > 0` for all `s ∈ ℝ` and period `L > 0`. -/
structure CurvatureTorsionData (L : ℝ) where
  hL : 0 < L
  κ : ℝ → ℝ
  τ : ℝ → ℝ
  hκ_smooth : ContDiff ℝ (⊤ : ℕ∞) κ
  hτ_smooth : ContDiff ℝ (⊤ : ℕ∞) τ
  hκ_pos : ∀ s, 0 < κ s
  hκ_periodic : ∀ s, κ (s + L) = κ s
  hτ_periodic : ∀ s, τ (s + L) = τ s

/-- Complex Bishop curvature `ψ(s) = k₁(s) + i k₂(s)` associated to real Bishop components
    `(k₁, k₂)`, allowing inflection points where `κ(s) = |ψ(s)| = 0`. -/
def complexCurvature (k₁ k₂ : ℝ → ℝ) (s : ℝ) : ℂ :=
  (k₁ s : ℂ) + Complex.I * (k₂ s : ℂ)

/-- General `L¹([0, L])` Bishop curvature data `(k₁, k₂, θ_B)` with period `L > 0` and normal
    holonomy `θ_B ∈ ℝ`, allowing inflection points (`κ = |ψ| ≥ 0`) and quasi-periodicity
    `ψ(s + L) = exp(-i θ_B) ψ(s)`. In `Theorem2_MagnusFenchel_Statement`, curve regularity is
    imposed directly via `ContDiff ℝ 2 γ`, matching Fenchel (1929). -/
structure BishopCurvatureData (L : ℝ) where
  hL : 0 < L
  k₁ : ℝ → ℝ
  k₂ : ℝ → ℝ
  θ_B : ℝ
  hk₁_int : IntegrableOn k₁ (Set.Icc 0 L) volume
  hk₂_int : IntegrableOn k₂ (Set.Icc 0 L) volume
  hψ_quasiperiodic :
    ∀ s, complexCurvature k₁ k₂ (s + L) =
      Complex.exp (-Complex.I * (θ_B : ℂ)) * complexCurvature k₁ k₂ s

/-- Complex Bishop curvature `ψ(s) = k₁(s) + i k₂(s)` of `BishopCurvatureData L`. -/
def BishopCurvatureData.ψ {L : ℝ} (B : BishopCurvatureData L) (s : ℝ) : ℂ :=
  complexCurvature B.k₁ B.k₂ s

/-- Non-negative scalar curvature `κ(s) = √(k₁(s)² + k₂(s)²) = |ψ(s)| ≥ 0` of Bishop data. -/
noncomputable def BishopCurvatureData.κ {L : ℝ} (B : BishopCurvatureData L) (s : ℝ) : ℝ :=
  Real.sqrt ((B.k₁ s) ^ 2 + (B.k₂ s) ^ 2)

/-- Membership predicate for the special orthogonal group `SO(3)`. -/
def IsSO3 (F : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  F.transpose * F = 1 ∧ F.det = 1

/-- Membership predicate for the special unitary group `SU(2)`. -/
def IsSU2 (U : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  U.conjTranspose * U = 1 ∧ U.det = 1

-- ============================================================================
-- 2. Frenet-Serret & Bishop Systems, Closure Levels & Global Periodicity
-- ============================================================================

/-- Skew-symmetric Frenet-Serret generator `Ω_FS(κ, τ) ∈ so(3)` acting on the right
    on the column frame `F(s) = [T(s), N(s), B(s)]` via `F'(s) = F(s) Ω_FS(κ(s), τ(s))`. -/
def frenetMatrix (κ τ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -κ, 0; κ, 0, -τ; 0, τ, 0]

/-- Skew-symmetric Bishop frame generator `Ω_B(k₁, k₂) ∈ so(3)`. -/
def bishopMatrix (k₁ k₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -k₁, -k₂; k₁, 0, 0; k₂, 0, 0]

/-- Normal-plane rotation matrix `R₁(θ) ∈ SO(3)` representing Bishop holonomy `θ_B`. -/
noncomputable def bishopHolonomyMatrix (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos θ, -Real.sin θ; 0, Real.sin θ, Real.cos θ]

/-- A normalized solution `(γ, F)` of the Frenet-Serret equations for `D`:
    `F(0) = I_3`, `γ(0) = 0`, `F(s) ∈ SO(3)`, `F'(s) = F(s) Ω_FS(κ(s), τ(s))`,
    and `γ'(s) = F(s) e₁` (unit-speed arc-length parametrization). -/
def IsFrenetSolution {L : ℝ} (D : CurvatureTorsionData L)
    (γ : ℝ → Fin 3 → ℝ) (F : ℝ → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  F 0 = 1 ∧
  γ 0 = 0 ∧
  (∀ s, IsSO3 (F s)) ∧
  (∀ s, HasDerivAt F (F s * frenetMatrix (D.κ s) (D.τ s)) s) ∧
  (∀ s i, HasDerivAt (fun t => γ t i) (F s i 0) s)

/-- A classical (`C¹` frame) normalized solution `(γ, F)` of the Bishop parallel-transport
    equations for `B`: `F(0) = I_3`, `γ(0) = 0`, `F(s) ∈ SO(3)`, `F'(s) = F(s) Ω_B(k₁(s), k₂(s))`,
    and `γ'(s) = F(s) e₁`. -/
def IsBishopSolution {L : ℝ} (B : BishopCurvatureData L)
    (γ : ℝ → Fin 3 → ℝ) (F : ℝ → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  F 0 = 1 ∧
  γ 0 = 0 ∧
  (∀ s, IsSO3 (F s)) ∧
  (∀ s, HasDerivAt F (F s * bishopMatrix (B.k₁ s) (B.k₂ s)) s) ∧
  (∀ s i, HasDerivAt (fun t => γ t i) (F s i 0) s)

/-- A Carathéodory (Bochner/Lebesgue integral) normalized solution `(γ, F)` of the Bishop
    parallel-transport system on `[0, L]` for general `L¹([0, L])` Bishop data `B`:
    `F(0) = I_3`, `γ(0) = 0`, `F` continuous on `[0, L]`, `F(s) ∈ SO(3)`,
    `F(s) = I_3 + ∫₀ˢ F(t) Ω_B(k₁(t), k₂(t)) dt`, and `γ(s) = ∫₀ˢ F(t) e₁ dt`
    (so `γ` is `C¹` with absolutely continuous unit tangent `T` and allows `k₁, k₂ ∈ L¹ \ C⁰`
    as well as inflection points `κ = 0`). -/
def IsBishopCaratheodorySolution {L : ℝ} (B : BishopCurvatureData L)
    (γ : ℝ → Fin 3 → ℝ) (F : ℝ → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  F 0 = 1 ∧
  γ 0 = 0 ∧
  ContinuousOn F (Set.Icc 0 L) ∧
  (∀ s ∈ Set.Icc 0 L, IsSO3 (F s)) ∧
  (∀ s ∈ Set.Icc 0 L, ∀ i j : Fin 3,
    F s i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
      ∫ t in (0 : ℝ)..s, (F t * bishopMatrix (B.k₁ t) (B.k₂ t)) i j) ∧
  (∀ s ∈ Set.Icc 0 L, ∀ i : Fin 3,
    γ s i = ∫ t in (0 : ℝ)..s, F t i 0)

/-- Level 1 closure (tangent closure): `T(L) = T(0)`. -/
def TangentClosed (F : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (L : ℝ) : Prop :=
  ∀ i : Fin 3, F L i 0 = F 0 i 0

/-- Level 2 closure (Frenet frame closure / monodromy identity): `F(L) = F(0)`. -/
def FrameClosed (F : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (L : ℝ) : Prop :=
  F L = F 0

/-- Level 2 closure for a Bishop frame with normal holonomy `θ_B`:
    `F_B(L) = F_B(0) R₁(θ_B)` (fixes the tangent and rotates the normal plane by `θ_B`). -/
def BishopFrameClosed (F : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (L θ_B : ℝ) : Prop :=
  F L = F 0 * bishopHolonomyMatrix θ_B

/-- Level 3 closure (position closure in `ℝ³`): `γ(L) = γ(0)`. -/
def PositionClosed (γ : ℝ → Fin 3 → ℝ) (L : ℝ) : Prop :=
  γ L = γ 0

/-- Global `L`-periodicity of a framed curve `(γ, F)` on all of `ℝ`. -/
def IsGloballyPeriodicCurve (γ : ℝ → Fin 3 → ℝ) (F : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (L : ℝ) : Prop :=
  ∀ s, F (s + L) = F s ∧ γ (s + L) = γ s

/-- Equivalence between endpoint closure (`F(L) = F(0) ∧ γ(L) = γ(0)`) and global `L`-periodicity
    on `ℝ` for every normalized Frenet-Serret solution of `L`-periodic data `D`. -/
def GlobalPeriodicityEquiv_Statement : Prop :=
  ∀ (L : ℝ) (D : CurvatureTorsionData L)
    (γ : ℝ → Fin 3 → ℝ) (F : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
    IsFrenetSolution D γ F →
    ((FrameClosed F L ∧ PositionClosed γ L) ↔ IsGloballyPeriodicCurve γ F L)

/-- **The Closed Curve Predicate in `ℝ³` (Frenet regime)**: smooth `L`-periodic data `D = (κ, τ)`
    with `κ > 0` generates a smooth closed space curve of length `L` in `ℝ³` if and only if its
    normalized Frenet-Serret integral `(γ, F)` satisfies both frame closure `F(L) = F(0)` and
    position closure `γ(L) = γ(0)`. -/
def IsClosedCurveInR3 (L : ℝ) (D : CurvatureTorsionData L) : Prop :=
  ∃ γ F, IsFrenetSolution D γ F ∧ FrameClosed F L ∧ PositionClosed γ L

/-- **The Closed Curve Predicate in `ℝ³` (general `L¹` Bishop regime)**: `L¹([0, L])` Bishop
    curvature data `B = (k₁, k₂, θ_B)` (allowing inflection points `κ = 0` and non-continuous
    `k₁, k₂ ∈ L¹`) generates a `C¹` closed space curve with absolutely continuous tangent of
    length `L` in `ℝ³` if and only if its normalized Carathéodory Bishop integral `(γ, F)`
    satisfies both Bishop frame closure `F(L) = F(0) R₁(θ_B)` and position closure `γ(L) = γ(0)`. -/
def IsClosedBishopCurveInR3 (L : ℝ) (B : BishopCurvatureData L) : Prop :=
  ∃ γ F, IsBishopCaratheodorySolution B γ F ∧
    BishopFrameClosed F L B.θ_B ∧ PositionClosed γ L

/-- **The Smooth Closed Curve Predicate in `ℝ³` (`C^∞` Bishop regime, allowing inflection points)**:
    smooth Bishop data `B` generates a `C^∞` closed Bishop-framed curve `(γ, F)` in `ℝ³`
    (covering curves with inflection points `κ = 0`). -/
def IsSmoothClosedBishopCurveInR3 (L : ℝ) (B : BishopCurvatureData L) : Prop :=
  ∃ γ F, ContDiff ℝ (⊤ : ℕ∞) γ ∧ (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun s => F s i j)) ∧
    IsBishopSolution B γ F ∧ BishopFrameClosed F L B.θ_B ∧ PositionClosed γ L

/-- **The Classical Closed Curve Problem in `ℝ³`**: a criterion `P(L, D)` characterizes
    closed space curves if and only if `IsClosedCurveInR3 L D ↔ P L D` for all `L > 0`
    and all smooth `L`-periodic `(κ, τ)` with `κ > 0`. -/
def SolvesClosedCurveProblem (P : ∀ (L : ℝ), CurvatureTorsionData L → Prop) : Prop :=
  ∀ (L : ℝ) (D : CurvatureTorsionData L), IsClosedCurveInR3 L D ↔ P L D

-- ============================================================================
-- 3. Bishop Holonomy, SU(2) Spinor Lift & Chen Iterated Integrals
-- ============================================================================

/-- Cumulative torsion phase `∫₀ˢ τ(ξ) dξ` used to lift `(κ, τ)` to complex Bishop curvature. -/
noncomputable def bishopPhase (τ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..s, τ ξ

/-- Normal holonomy angle `θ_B = -∫₀ᴸ τ(ξ) dξ` of the Bishop frame over `[0, L]`.
    With `ψ(s) = κ(s) exp(+i ∫₀ˢ τ)`, quasi-periodicity reads `ψ(s + L) = exp(-i θ_B) ψ(s)`. -/
noncomputable def bishopHolonomy (τ : ℝ → ℝ) (L : ℝ) : ℝ :=
  -(∫ ξ in (0 : ℝ)..L, τ ξ)

/-- Complex Bishop curvature `ψ(s) = κ(s) exp(+i ∫₀ˢ τ(ξ) dξ)` lifted from `(κ, τ)`. -/
noncomputable def complexBishopCurvature {L : ℝ} (D : CurvatureTorsionData L) (s : ℝ) : ℂ :=
  (D.κ s : ℂ) * Complex.exp (Complex.I * (bishopPhase D.τ s : ℂ))

/-- Cayley-Klein spinor matrix `U(a, b) ∈ SU(2)`. -/
def su2Matrix (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a, -starRingEnd ℂ b; b, starRingEnd ℂ a]

/-- Classical Zakharov-Shabat / Dirac spinor ODE for `(a(s), b(s))` lifted from complex Bishop
    curvature `ψ(s)`: `a'(s) = -(1/2) ψ(s) conj(b(s))`, `b'(s) = (1/2) ψ(s) conj(a(s))`,
    `a(0) = 1`, `b(0) = 0`. -/
def IsSpinorSolution (ψ : ℝ → ℂ) (a b : ℝ → ℂ) : Prop :=
  a 0 = 1 ∧
  b 0 = 0 ∧
  (∀ s, IsSU2 (su2Matrix (a s) (b s))) ∧
  (∀ s, HasDerivAt a (-(1 / 2 : ℂ) * ψ s * starRingEnd ℂ (b s)) s) ∧
  (∀ s, HasDerivAt b ((1 / 2 : ℂ) * ψ s * starRingEnd ℂ (a s)) s)

/-- Carathéodory (Bochner/Lebesgue integral) solution of the `SU(2)` spinor system on `[0, L]`
    for general `ψ ∈ L¹([0, L], ℂ)`, without requiring pointwise `HasDerivAt` where `ψ ∈ L¹ \ C⁰`:
    `a(s) = 1 - (1/2) ∫₀ˢ ψ(t) conj(b(t)) dt`, `b(s) = (1/2) ∫₀ˢ ψ(t) conj(a(t)) dt`. -/
def IsSpinorCaratheodorySolution (L : ℝ) (ψ : ℝ → ℂ) (a b : ℝ → ℂ) : Prop :=
  a 0 = 1 ∧
  b 0 = 0 ∧
  ContinuousOn a (Set.Icc 0 L) ∧
  ContinuousOn b (Set.Icc 0 L) ∧
  (∀ s ∈ Set.Icc 0 L, IsSU2 (su2Matrix (a s) (b s))) ∧
  (∀ s ∈ Set.Icc 0 L,
    a s = 1 - (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (b t)) ∧
  (∀ s ∈ Set.Icc 0 L,
    b s = (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (a t))

/-- Unit tangent vector `T(a, b) = (|a|² - |b|², 2 Re(ā b), 2 Im(ā b)) ∈ S²`. -/
def spinorTangent (a b : ℂ) : Fin 3 → ℝ :=
  ![Complex.normSq a - Complex.normSq b,
    2 * (starRingEnd ℂ a * b).re,
    2 * (starRingEnd ℂ a * b).im]

/-- Spinor closure conditions (i)–(iii) in `SU(2)` for smooth Frenet data `D = (κ, τ)`:
    (i) `b(L) = 0` (tangent closure),
    (ii) `a(L)² = exp(-i θ_B) = exp(+i ∫₀ᴸ τ)` (frame/holonomy closure),
    (iii) `∫₀ᴸ T(a(s), b(s)) ds = 0` (position closure in `ℝ³`). -/
def SpinorClosureConditions (L : ℝ) (D : CurvatureTorsionData L) : Prop :=
  ∃ a b : ℝ → ℂ,
    IsSpinorSolution (complexBishopCurvature D) a b ∧
    b L = 0 ∧
    (a L) ^ 2 = Complex.exp (-Complex.I * (bishopHolonomy D.τ L : ℂ)) ∧
    (∀ i : Fin 3, (∫ s in (0 : ℝ)..L, spinorTangent (a s) (b s) i) = 0)

/-- Spinor closure conditions (i)–(iii) in `SU(2)` for general `L¹([0, L])` Bishop data `B`:
    (i) `b(L) = 0` (Level 1 tangent closure),
    (ii) `a(L)² = exp(-i θ_B)` (Level 2 Bishop frame/holonomy closure),
    (iii) `∫₀ᴸ T(a(s), b(s)) ds = 0` (Level 3 position closure in `ℝ³`). -/
def BishopSpinorClosureConditions (L : ℝ) (B : BishopCurvatureData L) : Prop :=
  ∃ a b : ℝ → ℂ,
    IsSpinorCaratheodorySolution L B.ψ a b ∧
    b L = 0 ∧
    (a L) ^ 2 = Complex.exp (-Complex.I * (B.θ_B : ℂ)) ∧
    (∀ i : Fin 3, (∫ s in (0 : ℝ)..L, spinorTangent (a s) (b s) i) = 0)

/-- Explicit connection of the three closure levels (`TangentClosed`, `BishopFrameClosed`,
    `FrameClosed`, `PositionClosed`) with the `SU(2)` spinor components `(a, b)`:
    - Level 2 implies Level 1 (`BishopFrameClosed F L B.θ_B → TangentClosed F L` and
      `FrameClosed F L → TangentClosed F L`);
    - Level 1 (`TangentClosed F L`) is equivalent to `b(L) = 0`;
    - Level 2 (`BishopFrameClosed F L B.θ_B`) is equivalent to `b(L) = 0 ∧ a(L)² = exp(-i θ_B)`;
    - Level 3 (`PositionClosed γ L`) is equivalent to `∫₀ᴸ T(a(s), b(s)) ds = 0`. -/
def ClosureHierarchy_Statement : Prop :=
  (∀ (F : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (L θ_B : ℝ),
    (FrameClosed F L → TangentClosed F L) ∧
    (BishopFrameClosed F L θ_B → TangentClosed F L)) ∧
  (∀ (L : ℝ) (B : BishopCurvatureData L)
    (γ : ℝ → Fin 3 → ℝ) (F : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (a b : ℝ → ℂ),
    IsBishopCaratheodorySolution B γ F →
    IsSpinorCaratheodorySolution L B.ψ a b →
    (TangentClosed F L ↔ b L = 0) ∧
    (BishopFrameClosed F L B.θ_B ↔
      b L = 0 ∧ (a L) ^ 2 = Complex.exp (-Complex.I * (B.θ_B : ℂ))) ∧
    (PositionClosed γ L ↔
      ∀ i : Fin 3, (∫ s in (0 : ℝ)..L, spinorTangent (a s) (b s) i) = 0))

/-- Recursive pair `(I_{2m}, J_{2m+1})` of Chen iterated integrals for the `SU(2)` spinor ODE:
    `I_0(s) = 1`, `J_1(s) = (1/2) ∫₀ˢ ψ(t) dt`,
    `I_{2m+2}(s) = -(1/2) ∫₀ˢ ψ(t) conj(J_{2m+1}(t)) dt`,
    `J_{2m+3}(s) = (1/2) ∫₀ˢ ψ(t) conj(I_{2m+2}(t)) dt`. -/
noncomputable def chenPair (ψ : ℝ → ℂ) : ℕ → (ℝ → ℂ) × (ℝ → ℂ)
  | 0 =>
    (fun _ => 1, fun s => (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t)
  | m + 1 =>
    let prevJ := (chenPair ψ m).2
    let nextI := fun s => -(1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (prevJ t)
    let nextJ := fun s => (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψ t * starRingEnd ℂ (nextI t)
    (nextI, nextJ)

/-- Even-order Chen iterated integral `I_{2m}(s)` contributing to the spinor component `a(s)`. -/
noncomputable def chenI (ψ : ℝ → ℂ) (m : ℕ) (s : ℝ) : ℂ :=
  (chenPair ψ m).1 s

/-- Odd-order Chen iterated integral `J_{2m+1}(s)` contributing to the spinor component `b(s)`. -/
noncomputable def chenJ (ψ : ℝ → ℂ) (m : ℕ) (s : ℝ) : ℂ :=
  (chenPair ψ m).2 s

/-- Holomorphic (conjugation-free) Chen iterated-integral pair for a decoupled pair of complex
    potentials `(ψPlus, ψMinus)` on `[0, L]`, used to extend the `SU(2)` monodromy and Floquet
    discriminant analytically from `ℝ²` to `ℂ²` (when `ψMinus = conj ∘ ψPlus`, `holoChenI` agrees
    with `chenI` and `holoChenJ` agrees with `conj ∘ chenJ`). -/
noncomputable def holoChenPair (ψPlus ψMinus : ℝ → ℂ) : ℕ → (ℝ → ℂ) × (ℝ → ℂ)
  | 0 =>
    (fun _ => 1, fun s => (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψMinus t)
  | m + 1 =>
    let prevJ := (holoChenPair ψPlus ψMinus m).2
    let nextI := fun s => -(1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψPlus t * prevJ t
    let nextJ := fun s => (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..s, ψMinus t * nextI t
    (nextI, nextJ)

/-- Even-order holomorphic Chen iterated integral `I⁺_{2m}(s)`. -/
noncomputable def holoChenI (ψPlus ψMinus : ℝ → ℂ) (m : ℕ) (s : ℝ) : ℂ :=
  (holoChenPair ψPlus ψMinus m).1 s

/-- Odd-order holomorphic Chen iterated integral `J⁺_{2m+1}(s)`. -/
noncomputable def holoChenJ (ψPlus ψMinus : ℝ → ℂ) (m : ℕ) (s : ℝ) : ℂ :=
  (holoChenPair ψPlus ψMinus m).2 s

/-- Half total curvature norm parameter `K_L = (1/2) ∫₀ᴸ |ψ(s)| ds`. -/
noncomputable def chenNormParam (ψ : ℝ → ℂ) (L : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..L, ‖ψ s‖

-- ============================================================================
-- 4. Two-Parameter Test Family, Kovacic Potential & Floquet-Bessel Definitions
-- ============================================================================

/-- Two-parameter test family `κ(s) ≡ κ₀`, `τ(s) = 2 α cos(s)` of period `L = 2π`
    used in Theorems 1, 4, and 5 (`κ₀ > 0`). -/
noncomputable def twoParamFamily (κ₀ α : ℝ) (hκ : 0 < κ₀) : CurvatureTorsionData (2 * Real.pi) where
  hL := by linarith [Real.pi_pos]
  κ := fun _ => κ₀
  τ := fun s => 2 * α * Real.cos s
  hκ_smooth := contDiff_const
  hτ_smooth := contDiff_const.mul Real.contDiff_cos
  hκ_pos := fun _ => hκ
  hκ_periodic := fun _ => rfl
  hτ_periodic := fun s => by simp [Real.cos_add_two_pi]

/-- Schrödinger potential `r(z)` on `ℂ \ {0}` for the complexified spinor ODE of `twoParamFamily`
    under `z = exp(i s)`:
    `r(z) = α²/4 - α/(2z) + ((κ₀² - 1)/4 + α²/2)/z² + α/(2z³) + α²/(4z⁴)`. -/
noncomputable def kovacicPotential (κ₀ α : ℂ) (z : ℂ) : ℂ :=
  α ^ 2 / 4 - α / (2 * z) + ((κ₀ ^ 2 - 1) / 4 + α ^ 2 / 2) / z ^ 2 +
    α / (2 * z ^ 3) + α ^ 2 / (4 * z ^ 4)

/-- Logarithmic-derivative form of the second symmetric power third-order operator
    `L_3(r, y) / y = θ'' + 3 θ θ' + θ³ - 4 r θ - 2 r'` under `θ = y'/y`.
    Formulating Kovacic Case 2 via rational solutions `θ ∈ ℂ(z)` of `kovacicL3LogDeriv r θ = 0`
    avoids branch cuts and covers both integer and half-integer exponents `y(z) = z^(k/2) P(z)`
    (as well as all `y` with `y^2 ∈ ℂ(z)`). -/
noncomputable def kovacicL3LogDeriv (r θ : ℂ → ℂ) (z : ℂ) : ℂ :=
  iteratedDeriv 2 θ z + 3 * θ z * deriv θ z + (θ z) ^ 3 - 4 * r z * θ z - 2 * deriv r z

/-- Frame-closure locus `ℒ_ref` in the `(κ₀, α)` plane (`κ₀ > 0`) for the two-parameter family:
    parameters where the normalized Frenet-Serret frame satisfies `F(2π) = F(0)`. -/
def FrameClosureLocus : Set (Fin 2 → ℝ) :=
  {p | ∃ (hκ : 0 < p 0) (γ : ℝ → Fin 3 → ℝ) (F : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
    IsFrenetSolution (twoParamFamily (p 0) (p 1) hκ) γ F ∧ FrameClosed F (2 * Real.pi)}

/-- Complex Bishop curvature `ψ_{κ₀, α}(s) = κ₀ exp(2 i α sin s)` for the two-parameter family,
    defined holomorphically for all `(κ₀, α) ∈ ℂ²` (and agreeing with the real family under
    coercion `ℝ → ℂ`). -/
noncomputable def twoParamBishopCurvature (κ₀ α : ℂ) (s : ℝ) : ℂ :=
  κ₀ * Complex.exp (2 * Complex.I * α * (Real.sin s : ℂ))

/-- Canonical holomorphic `SL(2, ℂ)` monodromy matrix `U(2π; κ₀, α)` evaluated via the
    holomorphic Chen series on `ℂ²` (restricting to the `SU(2)` monodromy matrix
    `su2Matrix a b` for `(κ₀, α) ∈ ℝ²`). -/
noncomputable def twoParamMonodromy (κ₀ α : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let ψPlus := twoParamBishopCurvature κ₀ α
  let ψMinus := twoParamBishopCurvature κ₀ (-α)
  !![∑' m, holoChenI ψPlus ψMinus m (2 * Real.pi),
     -(∑' m, holoChenJ ψPlus ψMinus m (2 * Real.pi));
     ∑' m, holoChenJ ψMinus ψPlus m (2 * Real.pi),
     ∑' m, holoChenI ψMinus ψPlus m (2 * Real.pi)]

/-- Entire Floquet discriminant `Δ(κ₀, α) = tr U(2π; κ₀, α)` on `ℂ²` for the two-parameter
    family, compatible with real parameters via coercion `(κ₀ : ℂ), (α : ℂ)`. -/
noncomputable def floquetTrace (κ₀ α : ℂ) : ℂ :=
  Matrix.trace (twoParamMonodromy κ₀ α)

/-- Bessel function of the first kind of order zero:
    `J_0(z) = (1 / (2π)) ∫₀^{2π} exp(i z sin s) ds`. -/
noncomputable def besselJ0 (z : ℂ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ s in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * z * (Real.sin s : ℂ))

/-- Schrödinger potential `r_{Bessel,0}(x) = -1 - 1 / (4 x²)` for the Bessel `ν = 0` equation. -/
noncomputable def bessel0Potential (x : ℂ) : ℂ :=
  -1 - 1 / (4 * x ^ 2)

-- ============================================================================

end DG26.TheoremStatements
