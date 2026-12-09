import Statements.CoreDefinitions

open Matrix MeasureTheory

namespace DG26.TheoremStatements

/-!
# Statement of Theorem 3 (Global SU(2) Peano–Baker Characterization)
-/

/-- **Theorem 3 (Global SU(2) Spinor & Chen Iterated-Integral Characterization):**
    (1) Closure characterization in all three regularity regimes:
        (a) smooth Frenet-Serret specialization (`CurvatureTorsionData L`, `κ > 0`);
        (b) general `L¹([0, L])` Bishop regime (`IsClosedBishopCurveInR3 L B ↔
            BishopSpinorClosureConditions L B`, Carathéodory / `C¹` with absolutely continuous
            tangent, allowing inflection points `κ = 0`);
        (c) smooth `C^∞` Bishop regime under `ContDiff ℝ (⊤ : ℕ∞) B.k₁ ∧ ContDiff ℝ (⊤ : ℕ∞) B.k₂`
            (allowing inflection points `κ = 0` such as C4);
        together with the explicit closure hierarchy connecting `TangentClosed`,
        `BishopFrameClosed`, `FrameClosed`, `PositionClosed`, and `(a, b)`.
    (2) For every `L¹([0, L])` Bishop curvature datum `B`, the Chen iterated-integral series
        `∑' m, chenI B.ψ m s` and `∑' m, chenJ B.ψ m s` converge absolutely on `[0, L]`, and
        for every truncation order `N ≥ 2 K_L` the combined tail error satisfies
        `R_N ≤ K_L^N / N!`.
    (3) The Chen series `(a, b)` solves `IsSpinorCaratheodorySolution L B.ψ` for every
        `L¹([0, L])` Bishop datum `B`, and solves the classical ODE `IsSpinorSolution` for
        smooth `CurvatureTorsionData L` as well as smooth `BishopCurvatureData L`. -/
def Theorem3_SpinorCharacterization_Statement : Prop :=
  SolvesClosedCurveProblem SpinorClosureConditions ∧
  (∀ (L : ℝ) (B : BishopCurvatureData L),
    IsClosedBishopCurveInR3 L B ↔ BishopSpinorClosureConditions L B) ∧
  (∀ (L : ℝ) (B : BishopCurvatureData L),
    ContDiff ℝ (⊤ : ℕ∞) B.k₁ → ContDiff ℝ (⊤ : ℕ∞) B.k₂ →
      (IsSmoothClosedBishopCurveInR3 L B ↔ BishopSpinorClosureConditions L B)) ∧
  ClosureHierarchy_Statement ∧
  (∀ (L : ℝ) (B : BishopCurvatureData L) (s : ℝ),
    s ∈ Set.Icc 0 L →
    Summable (fun m => ‖chenI B.ψ m s‖) ∧
    Summable (fun m => ‖chenJ B.ψ m s‖) ∧
    ∀ N : ℕ, 2 * chenNormParam B.ψ L ≤ (N : ℝ) →
      ‖(∑' m, chenI B.ψ m s) - ∑ m ∈ Finset.range (N / 2 + 1), chenI B.ψ m s‖ +
      ‖(∑' m, chenJ B.ψ m s) - ∑ m ∈ Finset.range ((N + 1) / 2), chenJ B.ψ m s‖ ≤
        (chenNormParam B.ψ L) ^ N / (Nat.factorial N : ℝ)) ∧
  (∀ (L : ℝ) (B : BishopCurvatureData L),
    IsSpinorCaratheodorySolution L B.ψ
      (fun s => ∑' m, chenI B.ψ m s)
      (fun s => ∑' m, chenJ B.ψ m s)) ∧
  (∀ (L : ℝ) (D : CurvatureTorsionData L),
    IsSpinorSolution (complexBishopCurvature D)
      (fun s => ∑' m, chenI (complexBishopCurvature D) m s)
      (fun s => ∑' m, chenJ (complexBishopCurvature D) m s)) ∧
  (∀ (L : ℝ) (B : BishopCurvatureData L),
    ContDiff ℝ (⊤ : ℕ∞) B.k₁ → ContDiff ℝ (⊤ : ℕ∞) B.k₂ →
      IsSpinorSolution B.ψ
        (fun s => ∑' m, chenI B.ψ m s)
        (fun s => ∑' m, chenJ B.ψ m s))


end DG26.TheoremStatements
