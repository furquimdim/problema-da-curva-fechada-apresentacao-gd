import Statements.CoreDefinitions

open Matrix MeasureTheory

namespace DG26.TheoremStatements

/-!
# Statement of Theorem 6 (First-Order SE(3) Variation, Struve H_0, Symmetry Reduction and Fourier Support)
-/

/-- Struve function of order zero:
    `H₀(z) = (2 / π) ∫₀^{π/2} sin(z sin u) du`. -/
noncomputable def struveH0 (z : ℂ) : ℂ :=
  (2 / (Real.pi : ℂ)) * ∫ u in (0 : ℝ)..(Real.pi / 2), Complex.sin (z * (Real.sin u : ℂ))

/-- Spinor component `a(s)` for the two-parameter family via Chen series. -/
noncomputable def twoParamA (κ₀ α : ℝ) (s : ℝ) : ℂ :=
  ∑' m : ℕ, chenI (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) m s

/-- Spinor component `b(s)` for the two-parameter family via Chen series. -/
noncomputable def twoParamB (κ₀ α : ℝ) (s : ℝ) : ℂ :=
  ∑' m : ℕ, chenJ (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)) m s

/-- Position displacement vector `Δγ(κ₀, α) = ∫₀^{2π} T(a(s), b(s)) ds ∈ ℝ³`. -/
noncomputable def twoParamDisp (κ₀ α : ℝ) : Fin 3 → ℝ :=
  fun i => ∫ s in (0 : ℝ)..(2 * Real.pi),
    spinorTangent (twoParamA κ₀ α s) (twoParamB κ₀ α s) i

/-- Bessel function of the first kind of integer order `n : ℕ` via its power series:
    `J_n(z) = ∑_{k=0}^∞ ((-1)^k / (k! (n+k)!)) (z/2)^{n+2k}`. -/
noncomputable def besselJNat (n : ℕ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, ((-1 : ℂ) ^ k / ((Nat.factorial k : ℂ) * (Nat.factorial (n + k) : ℂ))) * (z / 2) ^ (n + 2 * k)

/-- **Theorem 6 (First-Order SE(3) Bessel/Struve Variation, Symmetry Reduction and Fourier Support):**
    (a) `struveH0` satisfies the inhomogeneous Bessel ODE `z H₀''(z) + H₀'(z) + z H₀(z) = 2 / π`,
        is linearly independent of the homogeneous Bessel kernel, and `J₀(2α)`, `H₀(2α)` are real
        for real `α`;
    (b) For every `α : ℝ`, `∂_{κ₀} Δγ(0, α) = (0, 2 π² Re(J₀(2α)), π² Re(H₀(2α)))`, and on the
        branch `Δ(κ₀, α) = 2` (`0 < κ₀`), `Δγ₂(κ₀, α) = 0`;
    (c) For every `α ≠ 0`, infinitely many Fourier modes `n : ℕ` of `exp(2 i α sin s)` are nonzero
        (every `n ≥ 2 α²` satisfies `J_n(2α) ≠ 0`), with super-exponential decay
        `‖J_n(2α)‖ ≤ |α|^n / n! * exp(α²)`. -/
def Theorem6_ResidualSE3_Statement : Prop :=
  (∀ z : ℂ,
    z * deriv (deriv struveH0) z + deriv struveH0 z + z * struveH0 z =
      2 / (Real.pi : ℂ)) ∧
  (∀ α : ℝ, (besselJ0 (2 * α : ℂ)).im = 0 ∧ (struveH0 (2 * α : ℂ)).im = 0) ∧
  (∀ y : ℂ → ℂ, (∀ z : ℂ, z * deriv (deriv y) z + deriv y z + z * y z = 0) → struveH0 ≠ y) ∧
  (∀ α : ℝ,
    HasDerivAt (fun κ₀ : ℝ => twoParamDisp κ₀ α)
      ![0, 2 * Real.pi ^ 2 * (besselJ0 (2 * α : ℂ)).re,
           Real.pi ^ 2 * (struveH0 (2 * α : ℂ)).re] 0) ∧
  (∀ κ₀ α : ℝ, 0 < κ₀ → floquetTrace (κ₀ : ℂ) (α : ℂ) = 2 → twoParamDisp κ₀ α 1 = 0) ∧
  (∀ α : ℝ, α ≠ 0 →
    Set.Infinite { n : ℕ |
      (1 / (2 * Real.pi : ℂ)) *
        ∫ s in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((2 * α : ℂ) * (Real.sin s : ℂ) - (n : ℂ) * (s : ℂ))) ≠ 0 }) ∧
  (∀ α : ℝ, α ≠ 0 → ∀ n : ℕ, 2 * α ^ 2 ≤ (n : ℝ) → besselJNat n (2 * α : ℂ) ≠ 0) ∧
  (∀ (n : ℕ) (α : ℝ),
    ‖besselJNat n (2 * α : ℂ)‖ ≤ |α| ^ n / (Nat.factorial n : ℝ) * Real.exp (α ^ 2))

end DG26.TheoremStatements
