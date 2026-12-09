import Statements.CoreDefinitions

open Matrix MeasureTheory

namespace DG26.TheoremStatements

/-!
# Statement of Theorem 4 (Zariski Density and Non-Algebraicity of Frame-Closure Locus)
-/

/-- **Theorem 4 (Global Non-Algebraicity and Zariski-Density of the Frame-Closure Locus `ℒ_ref`):**
    (1) `FrameClosureLocus` is characterized in `ℝ_{>0} × ℝ` by the Floquet discriminant level
        set `Δ(κ₀, α) = ±2`:
        `p ∈ FrameClosureLocus ↔ 0 < p 0 ∧ (floquetTrace (p 0) (p 1) = 2 ∨ floquetTrace (p 0) (p 1) = -2)`.
    (2) `floquetTrace` is separately entire in both complex variables on `ℂ²`, satisfies the global
        exponential-type bound `‖floquetTrace κ₀ α‖ ≤ 2 * exp(π ‖κ₀‖ + 4 ‖α‖)`, and evaluates on
        the axis `α = 0` to `floquetTrace κ₀ 0 = 2 cos(π κ₀)` for all `κ₀ : ℂ`.
    (3) `FrameClosureLocus` is Zariski-dense in `ℝ²` (the only real polynomial in `ℝ[κ₀, α]`
        vanishing on `FrameClosureLocus` is `P = 0`), and in particular is not the zero locus in
        `ℝ_{>0} × ℝ` of any finite system of real polynomials `S : Finset (MvPolynomial (Fin 2) ℝ)`. -/
def Theorem4_Transcendence_Statement : Prop :=
  (∀ p : Fin 2 → ℝ,
    p ∈ FrameClosureLocus ↔
      0 < p 0 ∧
        (floquetTrace (p 0 : ℂ) (p 1 : ℂ) = 2 ∨ floquetTrace (p 0 : ℂ) (p 1 : ℂ) = -2)) ∧
  (∀ α : ℂ, Differentiable ℂ (fun κ₀ : ℂ => floquetTrace κ₀ α)) ∧
  (∀ κ₀ : ℂ, Differentiable ℂ (fun α : ℂ => floquetTrace κ₀ α)) ∧
  (∀ κ₀ α : ℂ,
    ‖floquetTrace κ₀ α‖ ≤ 2 * Real.exp (Real.pi * ‖κ₀‖ + 4 * ‖α‖)) ∧
  (∀ κ₀ : ℂ,
    floquetTrace κ₀ 0 = 2 * Complex.cos ((Real.pi : ℂ) * κ₀)) ∧
  (∀ P : MvPolynomial (Fin 2) ℝ,
    (∀ p ∈ FrameClosureLocus, MvPolynomial.eval p P = 0) → P = 0) ∧
  (¬ ∃ S : Finset (MvPolynomial (Fin 2) ℝ),
    FrameClosureLocus = {p | 0 < p 0 ∧ ∀ P ∈ S, MvPolynomial.eval p P = 0})


end DG26.TheoremStatements
