import Statements.CoreDefinitions

open Matrix MeasureTheory

namespace DG26.TheoremStatements

/-!
# Statement of Theorem 2 (Magnus–Fenchel Universal Violation)
-/

/-- **Theorem 2 (Universal Violation of the Classical Magnus Sufficient Condition via Fenchel):**
    For every `C²` closed Bishop-framed curve `(γ, F)` of length `L` in `ℝ³` (requiring only
    `ContDiff ℝ 2 γ`, faithful to Fenchel 1929), the Bishop generator `Ω_B(s)` has exact spectral
    norm `‖Ω_B(s)‖₂ = √(k₁(s)² + k₂(s)²) = κ(s)` (attained at `e₁ = ![1, 0, 0]`), and its total
    curvature integral satisfies Fenchel's bound `2π ≤ ∫₀ᴸ κ(s) ds`, strictly exceeding the
    classical Magnus sufficient threshold `π`. -/
def Theorem2_MagnusFenchel_Statement : Prop :=
  ∀ (L : ℝ) (B : BishopCurvatureData L)
    (γ : ℝ → Fin 3 → ℝ) (F : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
    ContDiff ℝ 2 γ →
    IsBishopSolution B γ F →
    BishopFrameClosed F L B.θ_B →
    PositionClosed γ L →
    (∀ s : ℝ,
      (∀ v : Fin 3 → ℝ,
        (∑ i : Fin 3, ((bishopMatrix (B.k₁ s) (B.k₂ s)).mulVec v i) ^ 2) ≤
          ((B.k₁ s) ^ 2 + (B.k₂ s) ^ 2) * (∑ i : Fin 3, (v i) ^ 2)) ∧
      (∑ i : Fin 3, ((bishopMatrix (B.k₁ s) (B.k₂ s)).mulVec ![1, 0, 0] i) ^ 2) =
        (B.k₁ s) ^ 2 + (B.k₂ s) ^ 2) ∧
    2 * Real.pi ≤ (∫ s in (0 : ℝ)..L, B.κ s) ∧
    Real.pi < (∫ s in (0 : ℝ)..L, B.κ s)


end DG26.TheoremStatements
