import Statements.CoreDefinitions

open Matrix MeasureTheory

namespace DG26.TheoremStatements

/-!
# Statement of Theorem 1 (Kovacic Differential Galois Obstruction)
-/

/-- **Theorem 1 (Kovacic Differential Galois Obstruction for `twoParamFamily`):**
    For every `κ₀ > 0` and `α ≠ 0`, the Schrödinger potential `r = kovacicPotential κ₀ α`
    rules out all three cases of Kovacic's algorithm (1986):
    (1) Case 1: no rational solution `ω ∈ ℂ(z)` of the Riccati equation `ω' + ω² = r`;
    (2) Case 2: no rational solution `θ ∈ ℂ(z)` of the logarithmic-derivative second symmetric
        power equation `kovacicL3LogDeriv r θ = θ'' + 3 θ θ' + θ³ - 4 r θ - 2 r' = 0`
        (covering all `y` with `y'/y ∈ ℂ(z)`, including half-integer exponents);
    (3) Case 3 (finite primitive groups `A₄, S₄, A₅`, Kovacic 1986 §2.3): violated at both
        irregular singularities — `z = 0` is a pole of order `4 > 2` (`z⁴ r(z) → α²/4 ≠ 0` and
        `‖z² r(z)‖ → ∞` as `z → 0, z ≠ 0`) and `∞` has order `0 < 2` (`r(z) → α²/4 ≠ 0` and
        `‖z² r(z)‖ → ∞` as `‖z‖ → ∞`). -/
def Theorem1_KovacicObstruction_Statement : Prop :=
  ∀ (κ₀ α : ℝ), 0 < κ₀ → α ≠ 0 →
    (¬ ∃ (P Q : Polynomial ℂ), Q ≠ 0 ∧
      ∀ z : ℂ, z ≠ 0 → Q.eval z ≠ 0 →
        deriv (fun w => P.eval w / Q.eval w) z + (P.eval z / Q.eval z) ^ 2 =
          kovacicPotential (κ₀ : ℂ) (α : ℂ) z) ∧
    (¬ ∃ (P Q : Polynomial ℂ), Q ≠ 0 ∧
      ∀ z : ℂ, z ≠ 0 → Q.eval z ≠ 0 →
        kovacicL3LogDeriv (kovacicPotential (κ₀ : ℂ) (α : ℂ))
          (fun w => P.eval w / Q.eval w) z = 0) ∧
    (Filter.Tendsto (fun z : ℂ => z ^ 4 * kovacicPotential (κ₀ : ℂ) (α : ℂ) z)
        (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds ((α : ℂ) ^ 2 / 4)) ∧
      ((α : ℂ) ^ 2 / 4 ≠ 0) ∧
      Filter.Tendsto (fun z : ℂ => ‖z ^ 2 * kovacicPotential (κ₀ : ℂ) (α : ℂ) z‖)
        (nhdsWithin 0 {(0 : ℂ)}ᶜ) Filter.atTop ∧
      Filter.Tendsto (fun z : ℂ => kovacicPotential (κ₀ : ℂ) (α : ℂ) z)
        (Filter.comap norm Filter.atTop) (nhds ((α : ℂ) ^ 2 / 4)) ∧
      Filter.Tendsto (fun z : ℂ => ‖z ^ 2 * kovacicPotential (κ₀ : ℂ) (α : ℂ) z‖)
        (Filter.comap norm Filter.atTop) Filter.atTop)


end DG26.TheoremStatements
