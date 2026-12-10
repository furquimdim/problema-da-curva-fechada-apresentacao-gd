import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Shared Kovacic Rational-Function Helpers (DG-26)

Centralizes polynomial derivative, second-derivative, `L₃` numerator, coprime `gcd`
reduction, and `X`-factorization helpers shared across `Proof_T1_Case1`, `Proof_T1_Case2`,
`Proof_T5_Case1`, and `Proof_T5_Case2`.
-/

namespace DG26.KovacicCommon

open Polynomial

/-- First derivative of a rational function `P / Q` at `x` where `Q.eval x ≠ 0`. -/
lemma hasDerivAt_eval_div (P Q : Polynomial ℂ) {x : ℂ} (hQ : Q.eval x ≠ 0) :
    HasDerivAt (fun w => P.eval w / Q.eval w)
      (((derivative P).eval x * Q.eval x - P.eval x * (derivative Q).eval x) / (Q.eval x) ^ 2)
      x :=
  (P.hasDerivAt x).div (Q.hasDerivAt x) hQ

/-- Second derivative of a rational function `P / Q` at `z` where `Q.eval z ≠ 0`. -/
lemma iteratedDeriv_two_div_poly (P Q : Polynomial ℂ) {z : ℂ} (hQz : Q.eval z ≠ 0) :
    iteratedDeriv 2 (fun w => P.eval w / Q.eval w) z =
      ((derivative (derivative P)).eval z * (Q.eval z) ^ 2 -
        2 * (derivative P).eval z * (derivative Q).eval z * Q.eval z -
        P.eval z * (derivative (derivative Q)).eval z * Q.eval z +
        2 * P.eval z * ((derivative Q).eval z) ^ 2) / (Q.eval z) ^ 3 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  set N₁ : Polynomial ℂ := derivative P * Q - P * derivative Q
  set D₁ : Polynomial ℂ := Q ^ 2
  have hmem : ∀ᶠ w in nhds z, Q.eval w ≠ 0 :=
    (Q.hasDerivAt z).continuousAt.eventually_ne hQz
  have hev : deriv (fun w => P.eval w / Q.eval w) =ᶠ[nhds z]
      fun w => N₁.eval w / D₁.eval w := by
    filter_upwards [hmem] with w hw
    rw [(hasDerivAt_eval_div P Q hw).deriv]
    simp [N₁, D₁]
  rw [hev.deriv_eq]
  have hD₁z : D₁.eval z ≠ 0 := by
    simp only [D₁, eval_pow]
    exact pow_ne_zero 2 hQz
  rw [(hasDerivAt_eval_div N₁ D₁ hD₁z).deriv]
  have hN₁' : derivative N₁ = derivative (derivative P) * Q - P * derivative (derivative Q) := by
    simp only [N₁, derivative_sub, derivative_mul]
    ring
  have hD₁' : derivative D₁ = 2 * Q * derivative Q := by
    simp only [D₁, derivative_pow, Nat.cast_ofNat, pow_one, map_ofNat]
    ring
  rw [hN₁', hD₁']
  simp only [N₁, D₁, eval_sub, eval_mul, eval_pow, eval_ofNat]
  field_simp [hQz]
  ring

/-- Polynomial numerator `L(P, Q)` such that
    `(P / Q)'' + 3 (P / Q) (P / Q)' + (P / Q)³ = l3PolyNum P Q / Q³`. -/
noncomputable def l3PolyNum (P Q : Polynomial ℂ) : Polynomial ℂ :=
  derivative (derivative P) * Q ^ 2 - 2 * derivative P * derivative Q * Q -
    P * derivative (derivative Q) * Q + 2 * P * (derivative Q) ^ 2 +
    3 * P * derivative P * Q - 3 * P ^ 2 * derivative Q + P ^ 3

/-- `l3PolyNum` scales homogeneously of degree 3 under a common polynomial factor `d`. -/
lemma l3PolyNum_mul_left (d P Q : Polynomial ℂ) :
    l3PolyNum (d * P) (d * Q) = d ^ 3 * l3PolyNum P Q := by
  unfold l3PolyNum
  have hdP : derivative (d * P) = derivative d * P + d * derivative P := derivative_mul
  have hdQ : derivative (d * Q) = derivative d * Q + d * derivative Q := derivative_mul
  have hddP : derivative (derivative (d * P)) =
      derivative (derivative d) * P + 2 * derivative d * derivative P +
        d * derivative (derivative P) := by
    rw [hdP, derivative_add, derivative_mul, derivative_mul]
    ring
  have hddQ : derivative (derivative (d * Q)) =
      derivative (derivative d) * Q + 2 * derivative d * derivative Q +
        d * derivative (derivative Q) := by
    rw [hdQ, derivative_add, derivative_mul, derivative_mul]
    ring
  rw [hddP, hddQ, hdP, hdQ]
  ring

/-- Reduce a pair `(P, Q)` with `Q ≠ 0` by factoring out `gcd P Q` to obtain a coprime pair. -/
lemma exists_coprime_div_gcd (P Q : Polynomial ℂ) (hQ : Q ≠ 0) :
    ∃ d P₁ Q₁ : Polynomial ℂ, d ≠ 0 ∧ Q₁ ≠ 0 ∧ P = d * P₁ ∧ Q = d * Q₁ ∧ IsCoprime P₁ Q₁ := by
  letI := EuclideanDomain.gcdMonoid (Polynomial ℂ)
  set d := gcd P Q
  set P₁ := P / d
  set Q₁ := Q / d
  have hd : d ≠ 0 := fun h => hQ ((gcd_eq_zero_iff _ _).mp h).2
  have hP₁ : P = d * P₁ := (EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left P Q)).symm
  have hQ₁ : Q = d * Q₁ := (EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right P Q)).symm
  have hQ₁_ne : Q₁ ≠ 0 := fun h0 => hQ (by rw [hQ₁, h0, mul_zero])
  have hcop : IsCoprime P₁ Q₁ := isCoprime_div_gcd_div_gcd hQ
  exact ⟨d, P₁, Q₁, hd, hQ₁_ne, hP₁, hQ₁, hcop⟩

/-- Factor out all powers of `X` from a nonzero polynomial `Q`. -/
lemma factor_out_X (Q : Polynomial ℂ) (hQ : Q ≠ 0) :
    ∃ (m : ℕ) (Q₀ : Polynomial ℂ), Q = X ^ m * Q₀ ∧ Q₀.eval 0 ≠ 0 := by
  obtain ⟨Q₀, hfac, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ 0
  refine ⟨Q.rootMultiplicity 0, Q₀, by simpa using hfac, fun h0 => hndvd ?_⟩
  simpa using dvd_iff_isRoot.mpr (show Q₀.IsRoot 0 from h0)

/-- Coefficient vanishing from an upper bound on `natDegree`. -/
lemma coeff_eq_zero_of_natDegree_le_lt {p : Polynomial ℂ} {m n : ℕ}
    (hp : p.natDegree ≤ m) (hmn : m < n) : p.coeff n = 0 :=
  coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hmn)

end DG26.KovacicCommon
