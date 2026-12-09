import Statements.CoreDefinitions

open Matrix MeasureTheory

namespace DG26.TheoremStatements

/-!
# Statement of Theorem 5 (Parametric Bessel J_0 Identity and Kovacic Obstruction)
-/

/-- **Theorem 5 (Parametric Bessel `J_0` Identity and Kovacic Obstruction for `Δ(κ₀, α)`):**
    (1) For all `α : ℂ`, the second complex derivative of the entire Floquet discriminant
        `Δ(κ₀, α)` with respect to `κ₀` at `κ₀ = 0` satisfies the exact identity
        `∂²Δ/∂κ₀²|_{κ₀=0} = -2 π² J_0(2 α)²`.
    (2) The Bessel `ν = 0` Schrödinger potential `r_{Bessel,0}(x) = -1 - 1/(4 x²)` rules out
        all three cases of Kovacic's algorithm (1986):
        - Case 1: no rational Riccati solution `ω ∈ ℂ(x)`;
        - Case 2: no rational solution `θ ∈ ℂ(x)` of `kovacicL3LogDeriv r_{Bessel,0} θ = 0`
          (covering all integer and half-integer exponents without branch cuts);
        - Case 3 (finite primitive groups, Kovacic 1986 §2.3): violated at `∞` (order `0 < 2`,
          since `bessel0Potential x → -1 ≠ 0` and `‖x² bessel0Potential x‖ → ∞` as `‖x‖ → ∞`). -/
def Theorem5_BesselParametricObstruction_Statement : Prop :=
  (∀ α : ℂ,
    iteratedDeriv 2 (fun κ₀ : ℂ => floquetTrace κ₀ α) 0 =
      -2 * (Real.pi : ℂ) ^ 2 * (besselJ0 (2 * α)) ^ 2) ∧
  (¬ ∃ (P Q : Polynomial ℂ), Q ≠ 0 ∧
    ∀ x : ℂ, x ≠ 0 → Q.eval x ≠ 0 →
      deriv (fun w => P.eval w / Q.eval w) x + (P.eval x / Q.eval x) ^ 2 =
        bessel0Potential x) ∧
  (¬ ∃ (P Q : Polynomial ℂ), Q ≠ 0 ∧
    ∀ x : ℂ, x ≠ 0 → Q.eval x ≠ 0 →
      kovacicL3LogDeriv bessel0Potential (fun w => P.eval w / Q.eval w) x = 0) ∧
  (Filter.Tendsto bessel0Potential (Filter.comap norm Filter.atTop) (nhds (-1 : ℂ)) ∧
    Filter.Tendsto (fun x : ℂ => ‖x ^ 2 * bessel0Potential x‖)
      (Filter.comap norm Filter.atTop) Filter.atTop)


end DG26.TheoremStatements
