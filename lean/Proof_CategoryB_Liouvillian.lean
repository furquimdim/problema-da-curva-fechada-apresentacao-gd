import TheoremStatements
import Proof_T1_Case1
import Proof_T1_Case2
import Proof_T5_Case1
import Proof_T5_Case2
import Proof_T5_BesselDeriv
import Proof_FormalBridges_SE3
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Category B Formalization: Abstract Liouvillian Towers & Picard–Vessiot Bridges (DG-26)

This module advances the Category B formalization in the Lean 4 + Mathlib v4.21.0 kernel:

1. **Abstract Liouvillian Towers and Specialization at `κ₀ = 0` (Theorem 5 Category B Closure):**
   - `DifferentialRing R`: commutative ring with an additive Leibniz derivation `D : R → R`.
   - `IsLiouvillianOver K D`: inductive predicate for elements belonging to a Liouvillian tower
     over a subring `K` (closed under `K`, ring operations `+`, `-`, `*`, roots of nonzero
     polynomials over the tower, primitives `D y ∈ tower`, and exponentials of integrals
     `D y = u * y` with `y ≠ 0`).
   - `IsRegularLiouvillianOver K Dk Da eval0`: regular 2-derivation Liouvillian tower of germs
     at `κ₀ = 0` with specialization homomorphism `eval0 : R →+* S`.
   - `liouvillian_specialization_at_zero`: specialization preserves Liouvillianity of
     `eval0 (Dk.D (Dk.D f))`.
   - `theorem5_germ_tower_obstruction`: contrapositive obstruction ruling out membership of `Δ`
     in any regular Liouvillian tower of germs at `κ₀ = 0` whenever `eval0 (Dk.D (Dk.D Δ))`
     is non-Liouvillian over `K_S`.

2. **Picard–Vessiot Differential-Algebraic Bridges for Kovacic Cases 1 & 2 (Theorems 1 & 5):**
   - `schrodinger_to_riccati`: `w'' = r w` with `w z ≠ 0` implies `ω' + ω² = r` for `ω = w'/w`.
   - `schrodinger_product_satisfies_L3`: product `y = w₁ w₂` of two solutions of `w'' = r w`
     satisfies the second symmetric power equation `y''' - 4 r y' - 2 r' y = 0`.
   - `L3_to_kovacicL3LogDeriv`: `y''' - 4 r y' - 2 r' y = 0` with `y z ≠ 0` implies
     `θ'' + 3 θ θ' + θ³ - 4 r θ - 2 r' = 0` for `θ = y'/y`.
   - Integrated corollaries with `Proof_T1_Case1`, `Proof_T1_Case2`, `Proof_T5_Case1`,
     `Proof_T5_Case2`: `theorem1_no_rational_logDeriv_solution`,
     `theorem5_no_rational_logDeriv_solution`, `theorem1_no_rational_sym2_logDeriv`,
     `theorem5_no_rational_sym2_logDeriv`.
-/

namespace DG26.ProofCategoryBLiouvillian

open DG26.TheoremStatements Polynomial Filter Topology

-- ============================================================================
-- BLOCK 1: Abstract Differential Rings, Liouvillian Towers & Specialization
-- ============================================================================

/-- A commutative ring equipped with a derivation `D : R → R` satisfying
    additivity and the Leibniz product rule. -/
structure DifferentialRing (R : Type*) [CommRing R] where
  D : R → R
  map_add : ∀ x y, D (x + y) = D x + D y
  map_mul : ∀ x y, D (x * y) = D x * y + x * D y

namespace DifferentialRing

variable {R : Type*} [CommRing R] (dR : DifferentialRing R)

lemma map_zero : dR.D 0 = 0 := by
  have h := dR.map_add 0 0
  simp only [add_zero] at h
  exact (add_right_cancel (h.symm.trans (zero_add _).symm)).symm.symm

lemma map_one : dR.D 1 = 0 := by
  have h := dR.map_mul 1 1
  simp only [mul_one, one_mul] at h
  exact (add_right_cancel (h.symm.trans (zero_add _).symm)).symm.symm

lemma map_neg (x : R) : dR.D (-x) = -dR.D x := by
  have h : dR.D (x + -x) = dR.D x + dR.D (-x) := dR.map_add x (-x)
  rw [add_neg_cancel, dR.map_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma map_sub (x y : R) : dR.D (x - y) = dR.D x - dR.D y := by
  rw [sub_eq_add_neg, dR.map_add, dR.map_neg, ← sub_eq_add_neg]

lemma map_pow (x : R) : ∀ n : ℕ, dR.D (x ^ n) = (n : R) * x ^ (n - 1) * dR.D x
  | 0 => by simp [dR.map_one]
  | n + 1 => by
    rw [pow_succ, dR.map_mul, map_pow x n]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [show x ^ (m + 1) = x ^ m * x from pow_succ x m]
      ring

/-- Coefficientwise application of a derivation `dR.D` to a polynomial `p : Polynomial R`. -/
noncomputable def polyCoeffDeriv (p : Polynomial R) : Polynomial R :=
  p.sum (fun n a => Polynomial.monomial n (dR.D a))

lemma coeff_polyCoeffDeriv (p : Polynomial R) (n : ℕ) :
    (dR.polyCoeffDeriv p).coeff n = dR.D (p.coeff n) := by
  unfold polyCoeffDeriv Polynomial.sum
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hn : n ∈ p.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn; simp [hbn]
    · intro h; exact (h hn).elim
  · rw [Finset.sum_eq_zero]
    · have h0 : p.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      rw [h0, dR.map_zero]
    · intro b hb
      have hbn : b ≠ n := fun h => hn (h ▸ hb)
      simp [hbn]

lemma polyCoeffDeriv_add (p q : Polynomial R) :
    dR.polyCoeffDeriv (p + q) = dR.polyCoeffDeriv p + dR.polyCoeffDeriv q := by
  ext n
  simp [coeff_polyCoeffDeriv, Polynomial.coeff_add, dR.map_add]

lemma polyCoeffDeriv_monomial (n : ℕ) (a : R) :
    dR.polyCoeffDeriv (Polynomial.monomial n a) = Polynomial.monomial n (dR.D a) := by
  ext k
  rw [coeff_polyCoeffDeriv, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
  split_ifs with h
  · rfl
  · exact dR.map_zero

/-- Chain rule for applying a derivation `dR.D` to a polynomial evaluation `p.eval x`:
    `D(p(x)) = (p^D)(x) + p'(x) * D(x)`. -/
lemma map_eval (p : Polynomial R) (x : R) :
    dR.D (Polynomial.eval x p) =
      Polynomial.eval x (dR.polyCoeffDeriv p) +
        Polynomial.eval x (Polynomial.derivative p) * dR.D x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, dR.map_add, hp, hq, dR.polyCoeffDeriv_add,
      Polynomial.derivative_add, Polynomial.eval_add, Polynomial.eval_add]
    ring
  | monomial n a =>
    rw [Polynomial.eval_monomial, dR.map_mul, dR.map_pow, dR.polyCoeffDeriv_monomial,
      Polynomial.eval_monomial, Polynomial.derivative_monomial, Polynomial.eval_monomial]
    ring

end DifferentialRing

/-- Inductive predicate defining elements of a Liouvillian tower over a base subring `K`
    in a commutative ring `R` equipped with a derivation `D : R → R`.
    The tower is closed under:
    - elements of `K`,
    - ring operations `+`, `-`, `*`,
    - roots of nonzero polynomials with coefficients in the tower (algebraic extensions),
    - primitives `D y ∈ tower` (integrals),
    - exponentials of integrals `D y = u * y` with `u ∈ tower` and `y ≠ 0`. -/
inductive IsLiouvillianOver {R : Type*} [CommRing R] [IsDomain R] (K : Subring R) (D : R → R) : R → Prop
  | base {x : R} (hx : x ∈ K) : IsLiouvillianOver K D x
  | add {x y : R} (hx : IsLiouvillianOver K D x) (hy : IsLiouvillianOver K D y) :
      IsLiouvillianOver K D (x + y)
  | neg {x : R} (hx : IsLiouvillianOver K D x) : IsLiouvillianOver K D (-x)
  | mul {x y : R} (hx : IsLiouvillianOver K D x) (hy : IsLiouvillianOver K D y) :
      IsLiouvillianOver K D (x * y)
  | alg {x : R} (p : Polynomial R) (hp : p ≠ 0)
      (hcoeff : ∀ n, IsLiouvillianOver K D (p.coeff n))
      (hroot : Polynomial.eval x p = 0) :
      IsLiouvillianOver K D x
  | integral {y : R} (hDy : IsLiouvillianOver K D (D y)) :
      IsLiouvillianOver K D y
  | exp {y u : R} (hy : y ≠ 0) (hu : IsLiouvillianOver K D u) (hDy : D y = u * y) :
      IsLiouvillianOver K D y

namespace IsLiouvillianOver

variable {R : Type*} [CommRing R] [IsDomain R] {K : Subring R} {D : R → R}

lemma zero : IsLiouvillianOver K D 0 := .base K.zero_mem

lemma one : IsLiouvillianOver K D 1 := .base K.one_mem

lemma sub {x y : R} (hx : IsLiouvillianOver K D x) (hy : IsLiouvillianOver K D y) :
    IsLiouvillianOver K D (x - y) := by
  rw [sub_eq_add_neg]
  exact .add hx (.neg hy)

lemma pow {x : R} (hx : IsLiouvillianOver K D x) : ∀ n : ℕ, IsLiouvillianOver K D (x ^ n)
  | 0 => by simpa using one
  | n + 1 => by
    rw [pow_succ]
    exact .mul (pow hx n) hx

lemma natCast : ∀ n : ℕ, IsLiouvillianOver K D (n : R)
  | 0 => by simpa using zero
  | n + 1 => by
    rw [Nat.cast_succ]
    exact .add (natCast n) one

/-- Any polynomial with coefficients in `IsLiouvillianOver K D` evaluated at an element
    of `IsLiouvillianOver K D` remains in `IsLiouvillianOver K D`. -/
lemma eval_poly {x : R} (hx : IsLiouvillianOver K D x) (p : Polynomial R)
    (hcoeff : ∀ n, IsLiouvillianOver K D (p.coeff n)) :
    IsLiouvillianOver K D (Polynomial.eval x p) := by
  rw [Polynomial.eval_eq_sum_range]
  induction p.natDegree + 1 with
  | zero => simp [zero]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    exact .add ih (.mul (hcoeff m) (hx.pow m))

/-- Linear closure: if `a * z + b = 0` with `a ≠ 0` and `a, b` in the Liouvillian tower,
    then `z` is algebraic of degree 1 over the tower, hence in `IsLiouvillianOver K D`. -/
lemma of_linear_eq_zero {a b z : R} (ha_ne : a ≠ 0)
    (ha : IsLiouvillianOver K D a) (hb : IsLiouvillianOver K D b)
    (heq : a * z + b = 0) :
    IsLiouvillianOver K D z := by
  refine .alg (Polynomial.C a * Polynomial.X + Polynomial.C b) ?_ ?_ ?_
  · intro h0
    have h1 := congr_arg (fun p : Polynomial R => p.coeff 1) h0
    simp at h1
    exact ha_ne h1
  · intro n
    rcases n with _ | (_ | n)
    · simpa using hb
    · simpa using ha
    · simpa using zero
  · simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using heq

end IsLiouvillianOver

/-- Regular 2-derivation Liouvillian tower of germs at `κ₀ = 0` in `(R, Dk, Da)` with
    specialization homomorphism `eval0 : R →+* S`:
    - algebraic extensions are unramified at `κ₀ = 0` (`eval0 (p'(x)) ≠ 0`),
    - integral steps are primitives with respect to `Da`,
    - exponential steps satisfy `Da y = u * y`, `Dk y = v * y` with `eval0 y ≠ 0`. -/
inductive IsRegularLiouvillianOver {R S : Type*} [CommRing R] [CommRing S]
    (K : Subring R) (Dk Da : DifferentialRing R) (eval0 : R →+* S) : R → Prop
  | base {x : R} (hx : x ∈ K) : IsRegularLiouvillianOver K Dk Da eval0 x
  | add {x y : R} (hx : IsRegularLiouvillianOver K Dk Da eval0 x)
      (hy : IsRegularLiouvillianOver K Dk Da eval0 y) :
      IsRegularLiouvillianOver K Dk Da eval0 (x + y)
  | neg {x : R} (hx : IsRegularLiouvillianOver K Dk Da eval0 x) :
      IsRegularLiouvillianOver K Dk Da eval0 (-x)
  | mul {x y : R} (hx : IsRegularLiouvillianOver K Dk Da eval0 x)
      (hy : IsRegularLiouvillianOver K Dk Da eval0 y) :
      IsRegularLiouvillianOver K Dk Da eval0 (x * y)
  | alg {x : R} (p : Polynomial R)
      (hcoeff : ∀ n, IsRegularLiouvillianOver K Dk Da eval0 (p.coeff n))
      (hroot : Polynomial.eval x p = 0)
      (hreg : eval0 (Polynomial.eval x (Polynomial.derivative p)) ≠ 0) :
      IsRegularLiouvillianOver K Dk Da eval0 x
  | integral {y : R} (hDa : IsRegularLiouvillianOver K Dk Da eval0 (Da.D y)) :
      IsRegularLiouvillianOver K Dk Da eval0 y
  | exp {y u v : R} (hy : eval0 y ≠ 0)
      (hu : IsRegularLiouvillianOver K Dk Da eval0 u)
      (hv : IsRegularLiouvillianOver K Dk Da eval0 v)
      (hDa : Da.D y = u * y) (hDk : Dk.D y = v * y) :
      IsRegularLiouvillianOver K Dk Da eval0 y

/-- Helper: applying a ring homomorphism `eval0` to `p.eval x` equals `(p.map eval0).eval (eval0 x)`. -/
private lemma eval0_eval_poly_eq {R S : Type*} [CommRing R] [CommRing S]
    (eval0 : R →+* S) (p : Polynomial R) (x : R) :
    eval0 (Polynomial.eval x p) = Polynomial.eval (eval0 x) (p.map eval0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.eval_add, map_add, hp, hq]
  | monomial n a =>
    simp [Polynomial.eval_monomial, map_mul, map_pow]

/-- Helper: if all coefficients of `p` map into `IsLiouvillianOver K_S DS.D` under `eval0`,
    and `eval0 x` is in `IsLiouvillianOver K_S DS.D`, then so is `eval0 (p.eval x)`. -/
private lemma isLiouvillianOver_eval0_eval {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    {K_S : Subring S} {D_S : S → S} (eval0 : R →+* S) {x : R}
    (hx : IsLiouvillianOver K_S D_S (eval0 x)) (p : Polynomial R)
    (hp : ∀ n, IsLiouvillianOver K_S D_S (eval0 (p.coeff n))) :
    IsLiouvillianOver K_S D_S (eval0 (Polynomial.eval x p)) := by
  rw [eval0_eval_poly_eq]
  refine IsLiouvillianOver.eval_poly hx (p.map eval0) (fun n => ?_)
  rw [Polynomial.coeff_map]
  exact hp n

/-- Full 2-jet specialization theorem for regular Liouvillian towers at `κ₀ = 0`:
    if `f` lies in a regular Liouvillian tower over `K` with commuting derivations `Dk`, `Da`
    and specialization `eval0 : R →+* S` commuting with `Da`, then `eval0 f`, `eval0 (Dk f)`,
    and `eval0 (Dk (Dk f))` all lie in `IsLiouvillianOver K_S DS.D`. -/
theorem liouvillian_specialization_at_zero_jet2
    {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    (K : Subring R) (K_S : Subring S)
    (Dk Da : DifferentialRing R) (DS : DifferentialRing S)
    (eval0 : R →+* S)
    (hcomm : ∀ x, Dk.D (Da.D x) = Da.D (Dk.D x))
    (heval_Da : ∀ x, eval0 (Da.D x) = DS.D (eval0 x))
    (hK_Dk : ∀ x ∈ K, Dk.D x ∈ K)
    (hK_eval : ∀ x ∈ K, eval0 x ∈ K_S)
    {f : R} (hf : IsRegularLiouvillianOver K Dk Da eval0 f) :
    IsLiouvillianOver K_S DS.D (eval0 f) ∧
      IsLiouvillianOver K_S DS.D (eval0 (Dk.D f)) ∧
      IsLiouvillianOver K_S DS.D (eval0 (Dk.D (Dk.D f))) := by
  induction hf with
  | base hx =>
    exact ⟨.base (hK_eval _ hx),
           .base (hK_eval _ (hK_Dk _ hx)),
           .base (hK_eval _ (hK_Dk _ (hK_Dk _ hx)))⟩
  | add _ _ ihx ihy =>
    refine ⟨?_, ?_, ?_⟩
    · rw [map_add]; exact .add ihx.1 ihy.1
    · rw [Dk.map_add, map_add]; exact .add ihx.2.1 ihy.2.1
    · rw [Dk.map_add, Dk.map_add, map_add]; exact .add ihx.2.2 ihy.2.2
  | neg _ ihx =>
    refine ⟨?_, ?_, ?_⟩
    · rw [map_neg]; exact .neg ihx.1
    · rw [Dk.map_neg, map_neg]; exact .neg ihx.2.1
    · rw [Dk.map_neg, Dk.map_neg, map_neg]; exact .neg ihx.2.2
  | mul _ _ ihx ihy =>
    refine ⟨?_, ?_, ?_⟩
    · rw [map_mul]; exact .mul ihx.1 ihy.1
    · rw [Dk.map_mul, map_add, map_mul, map_mul]
      exact .add (.mul ihx.2.1 ihy.1) (.mul ihx.1 ihy.2.1)
    · rw [Dk.map_mul, Dk.map_add, Dk.map_mul, Dk.map_mul]
      simp only [map_add, map_mul]
      exact .add
        (.add (.mul ihx.2.2 ihy.1) (.mul ihx.2.1 ihy.2.1))
        (.add (.mul ihx.2.1 ihy.2.1) (.mul ihx.1 ihy.2.2))
  | @alg x p _ hroot hreg ih =>
    -- Step 1: `eval0 x` is algebraic over the S-tower via `p.map eval0`
    have heval_x : IsLiouvillianOver K_S DS.D (eval0 x) := by
      refine .alg (p.map eval0) ?_ ?_ ?_
      · intro hp0
        apply hreg
        have hd0 : Polynomial.derivative (p.map eval0) = 0 := by rw [hp0, Polynomial.derivative_zero]
        have hmap_deriv : (Polynomial.derivative p).map eval0 = Polynomial.derivative (p.map eval0) :=
          (Polynomial.derivative_map p eval0).symm
        rw [eval0_eval_poly_eq, hmap_deriv, hd0, Polynomial.eval_zero]
      · intro n
        rw [Polynomial.coeff_map]
        exact (ih n).1
      · rw [← eval0_eval_poly_eq, hroot, map_zero]
    -- Helpers for coefficients of derivative and polyCoeffDeriv
    have hcoeff_dp : ∀ n, IsLiouvillianOver K_S DS.D (eval0 ((Polynomial.derivative p).coeff n)) := by
      intro n
      rw [Polynomial.coeff_derivative, map_mul, map_add, map_natCast, map_one]
      exact .mul (ih (n + 1)).1 (.add (IsLiouvillianOver.natCast n) IsLiouvillianOver.one)
    have hcoeff_Dk_p : ∀ n, IsLiouvillianOver K_S DS.D (eval0 ((Dk.polyCoeffDeriv p).coeff n)) := by
      intro n
      rw [Dk.coeff_polyCoeffDeriv]
      exact (ih n).2.1
    have hcoeff_Dk_dp :
        ∀ n, IsLiouvillianOver K_S DS.D (eval0 ((Dk.polyCoeffDeriv (Polynomial.derivative p)).coeff n)) := by
      intro n
      rw [Dk.coeff_polyCoeffDeriv, Polynomial.coeff_derivative]
      have hmul : Dk.D (p.coeff (n + 1) * ((n : R) + 1)) =
          Dk.D (p.coeff (n + 1)) * ((n : R) + 1) := by
        rw [Dk.map_mul, Dk.map_add, Dk.map_one]
        have hnat : ∀ m : ℕ, Dk.D (m : R) = 0 := by
          intro m
          induction m with
          | zero => simpa using Dk.map_zero
          | succ k ihk => rw [Nat.cast_succ, Dk.map_add, ihk, Dk.map_one, add_zero]
        rw [hnat n, add_zero, mul_zero, add_zero]
      rw [hmul, map_mul, map_add, map_natCast, map_one]
      exact .mul (ih (n + 1)).2.1 (.add (IsLiouvillianOver.natCast n) IsLiouvillianOver.one)
    have hcoeff_ddp :
        ∀ n, IsLiouvillianOver K_S DS.D
          (eval0 ((Polynomial.derivative (Polynomial.derivative p)).coeff n)) := by
      intro n
      rw [Polynomial.coeff_derivative, map_mul, map_add, map_natCast, map_one]
      exact .mul (hcoeff_dp (n + 1)) (.add (IsLiouvillianOver.natCast n) IsLiouvillianOver.one)
    have hcoeff_Dk2_p :
        ∀ n, IsLiouvillianOver K_S DS.D
          (eval0 ((Dk.polyCoeffDeriv (Dk.polyCoeffDeriv p)).coeff n)) := by
      intro n
      rw [Dk.coeff_polyCoeffDeriv, Dk.coeff_polyCoeffDeriv]
      exact (ih n).2.2
    have hcoeff_d_Dk_p :
        ∀ n, IsLiouvillianOver K_S DS.D
          (eval0 ((Polynomial.derivative (Dk.polyCoeffDeriv p)).coeff n)) := by
      intro n
      rw [Polynomial.coeff_derivative, map_mul, map_add, map_natCast, map_one]
      exact .mul (hcoeff_Dk_p (n + 1)) (.add (IsLiouvillianOver.natCast n) IsLiouvillianOver.one)
    -- Step 2: First differentiation of `p(x) = 0` yields `p'(x) * Dk(x) + (p^{Dk})(x) = 0`
    set q : R := Polynomial.eval x (Polynomial.derivative p)
    set r₁ : R := Polynomial.eval x (Dk.polyCoeffDeriv p)
    have hdiff1 : q * Dk.D x + r₁ = 0 := by
      have h := Dk.map_eval p x
      rw [hroot, Dk.map_zero] at h
      calc q * Dk.D x + r₁ = r₁ + q * Dk.D x := add_comm _ _
        _ = 0 := h.symm
    have hq_liouv : IsLiouvillianOver K_S DS.D (eval0 q) :=
      isLiouvillianOver_eval0_eval eval0 heval_x (Polynomial.derivative p) hcoeff_dp
    have hr₁_liouv : IsLiouvillianOver K_S DS.D (eval0 r₁) :=
      isLiouvillianOver_eval0_eval eval0 heval_x (Dk.polyCoeffDeriv p) hcoeff_Dk_p
    have heval_Dkx : IsLiouvillianOver K_S DS.D (eval0 (Dk.D x)) := by
      refine IsLiouvillianOver.of_linear_eq_zero hreg hq_liouv hr₁_liouv ?_
      rw [← map_mul, ← map_add, hdiff1, map_zero]
    -- Step 3: Second differentiation yields `q * Dk²(x) + (Dk(q) * Dk(x) + Dk(r₁)) = 0`
    have hdiff2 : q * Dk.D (Dk.D x) + (Dk.D q * Dk.D x + Dk.D r₁) = 0 := by
      have h := congr_arg Dk.D hdiff1
      rw [Dk.map_add, Dk.map_mul, Dk.map_zero] at h
      calc q * Dk.D (Dk.D x) + (Dk.D q * Dk.D x + Dk.D r₁)
          = Dk.D q * Dk.D x + q * Dk.D (Dk.D x) + Dk.D r₁ := by ring
        _ = 0 := h
    have hDkq_liouv : IsLiouvillianOver K_S DS.D (eval0 (Dk.D q)) := by
      rw [Dk.map_eval (Polynomial.derivative p) x, map_add, map_mul]
      exact .add
        (isLiouvillianOver_eval0_eval eval0 heval_x _ hcoeff_Dk_dp)
        (.mul (isLiouvillianOver_eval0_eval eval0 heval_x _ hcoeff_ddp) heval_Dkx)
    have hDkr₁_liouv : IsLiouvillianOver K_S DS.D (eval0 (Dk.D r₁)) := by
      rw [Dk.map_eval (Dk.polyCoeffDeriv p) x, map_add, map_mul]
      exact .add
        (isLiouvillianOver_eval0_eval eval0 heval_x _ hcoeff_Dk2_p)
        (.mul (isLiouvillianOver_eval0_eval eval0 heval_x _ hcoeff_d_Dk_p) heval_Dkx)
    have heval_Dk2x : IsLiouvillianOver K_S DS.D (eval0 (Dk.D (Dk.D x))) := by
      refine IsLiouvillianOver.of_linear_eq_zero hreg hq_liouv
        (.add (.mul hDkq_liouv heval_Dkx) hDkr₁_liouv) ?_
      rw [← map_mul, ← map_mul, ← map_add, ← map_add, hdiff2, map_zero]
    exact ⟨heval_x, heval_Dkx, heval_Dk2x⟩
  | @integral y _ ih =>
    refine ⟨?_, ?_, ?_⟩
    · refine .integral ?_
      rw [← heval_Da]
      exact ih.1
    · refine .integral ?_
      rw [← heval_Da, ← hcomm]
      exact ih.2.1
    · refine .integral ?_
      rw [← heval_Da, ← hcomm, ← hcomm]
      exact ih.2.2
  | @exp y u v hy _ _ hDa hDk ihu ihv =>
    have hy0 : IsLiouvillianOver K_S DS.D (eval0 y) := by
      refine .exp hy ihu.1 ?_
      rw [← heval_Da, hDa, map_mul]
    have hy1 : IsLiouvillianOver K_S DS.D (eval0 (Dk.D y)) := by
      rw [hDk, map_mul]
      exact .mul ihv.1 hy0
    have hy2 : IsLiouvillianOver K_S DS.D (eval0 (Dk.D (Dk.D y))) := by
      rw [hDk, Dk.map_mul, map_add, map_mul, map_mul]
      exact .add (.mul ihv.2.1 hy0) (.mul ihv.1 hy1)
    exact ⟨hy0, hy1, hy2⟩

/-- **Liouvillian Specialization Theorem at `κ₀ = 0`:**
    If `f` lies in a regular Liouvillian tower over `K` in `(R, Dk, Da)` with specialization
    `eval0 : R →+* S` commuting with `Da`, then `eval0 (Dk.D (Dk.D f))` lies in the
    corresponding Liouvillian tower `IsLiouvillianOver K_S DS.D` in `S`. -/
theorem liouvillian_specialization_at_zero
    {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    (K : Subring R) (K_S : Subring S)
    (Dk Da : DifferentialRing R) (DS : DifferentialRing S)
    (eval0 : R →+* S)
    (hcomm : ∀ x, Dk.D (Da.D x) = Da.D (Dk.D x))
    (heval_Da : ∀ x, eval0 (Da.D x) = DS.D (eval0 x))
    (hK_Dk : ∀ x ∈ K, Dk.D x ∈ K)
    (hK_eval : ∀ x ∈ K, eval0 x ∈ K_S)
    {f : R} (hf : IsRegularLiouvillianOver K Dk Da eval0 f) :
    IsLiouvillianOver K_S DS.D (eval0 (Dk.D (Dk.D f))) :=
  (liouvillian_specialization_at_zero_jet2 K K_S Dk Da DS eval0 hcomm heval_Da hK_Dk hK_eval hf).2.2

/-- **Theorem 5 Germ-Tower Obstruction (Contrapositive):**
    If `eval0 (Dk.D (Dk.D Δ))` does not belong to the Liouvillian tower over `K_S` in `S`
    (such as `-2 π² J_0(2 α)²`), then `Δ` cannot belong to any regular Liouvillian tower
    of germs at `κ₀ = 0` over `K`. -/
theorem theorem5_germ_tower_obstruction
    {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    (K : Subring R) (K_S : Subring S)
    (Dk Da : DifferentialRing R) (DS : DifferentialRing S)
    (eval0 : R →+* S)
    (hcomm : ∀ x, Dk.D (Da.D x) = Da.D (Dk.D x))
    (heval_Da : ∀ x, eval0 (Da.D x) = DS.D (eval0 x))
    (hK_Dk : ∀ x ∈ K, Dk.D x ∈ K)
    (hK_eval : ∀ x ∈ K, eval0 x ∈ K_S)
    {Δ : R}
    (hnonliouv : ¬ IsLiouvillianOver K_S DS.D (eval0 (Dk.D (Dk.D Δ)))) :
    ¬ IsRegularLiouvillianOver K Dk Da eval0 Δ :=
  fun hreg =>
    hnonliouv (liouvillian_specialization_at_zero K K_S Dk Da DS eval0 hcomm heval_Da hK_Dk hK_eval hreg)


/-- Subring of entire holomorphic functions `ℂ → ℂ` (genuine integral domain by the
    identity theorem for analytic functions on the connected domain `ℂ`, avoiding the
    zero-divisor / idempotent collapse of the total function ring `ℂ → ℂ`). -/
def entireSubring : Subring (ℂ → ℂ) where
  carrier := { f : ℂ → ℂ | Differentiable ℂ f }
  mul_mem' hf hg := hf.mul hg
  one_mem' := differentiable_const 1
  add_mem' hf hg := hf.add hg
  zero_mem' := differentiable_const 0
  neg_mem' hf := hf.neg

abbrev EntireFun : Type := entireSubring

instance : Nontrivial EntireFun :=
  ⟨⟨⟨fun _ => 1, differentiable_const 1⟩, ⟨fun _ => 0, differentiable_const 0⟩, by
    intro h
    have h0 := congr_fun (congr_arg Subtype.val h) 0
    simp at h0⟩⟩

instance : NoZeroDivisors EntireFun where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} hfg := by
    by_contra h
    push_neg at h
    rcases h with ⟨hf_ne, hg_ne⟩
    have hf_ex : ∃ z₀ : ℂ, f.val z₀ ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hf_ne (Subtype.ext (funext hall))
    rcases hf_ex with ⟨z₀, hz₀⟩
    have hopen : IsOpen { z : ℂ | f.val z ≠ 0 } :=
      isOpen_ne.preimage f.prop.continuous
    have hg_ev : g.val =ᶠ[nhds z₀] 0 := by
      filter_upwards [hopen.mem_nhds hz₀] with z hz
      have hmul : f.val z * g.val z = 0 := congr_fun (congr_arg Subtype.val hfg) z
      exact (mul_eq_zero.mp hmul).resolve_left hz
    have hg_an : AnalyticOnNhd ℂ g.val Set.univ :=
      g.prop.differentiableOn.analyticOnNhd isOpen_univ
    have hg_zero : Set.EqOn g.val 0 Set.univ :=
      hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        PreconnectedSpace.isPreconnected_univ (Set.mem_univ z₀) hg_ev
    exact hg_ne (Subtype.ext (funext fun z => hg_zero (Set.mem_univ z)))

instance : IsDomain EntireFun := NoZeroDivisors.to_isDomain EntireFun

/-- Genuine complex derivation `d/dα` on the integral domain `EntireFun`. -/
noncomputable def entireDiffRing : DifferentialRing EntireFun where
  D f := ⟨deriv f.val, fun z => (f.prop.analyticAt z).deriv.differentiableAt⟩
  map_add f g := by
    apply Subtype.ext
    funext z
    exact deriv_add (f.prop z) (g.prop z)
  map_mul f g := by
    apply Subtype.ext
    funext z
    simpa [mul_comm, add_comm] using deriv_mul (f.prop z) (g.prop z)

/-- Coordinate function `α ↦ α` in `EntireFun`. -/
def entireId : EntireFun := ⟨id, differentiable_id⟩

/-- Non-vacuity check: `entireDiffRing` represents the genuine nonzero derivation `d/dα`,
    satisfying `entireDiffRing.D entireId = 1` (impossible on `ℂ → ℂ`). -/
theorem entireDiffRing_deriv_id : entireDiffRing.D entireId = 1 := by
  apply Subtype.ext
  funext z
  simp [entireDiffRing, entireId, deriv_id'']

/-- The entire function `α ↦ -2 π² J₀(2 α)²` as an element of the integral domain `EntireFun`. -/
noncomputable def besselJ0SqEntire : EntireFun :=
  ⟨fun α : ℂ => -2 * (Real.pi : ℂ) ^ 2 * (besselJ0 (2 * α)) ^ 2, by
    have hJ : Differentiable ℂ besselJ0 := fun z =>
      (DG26.ProofFormalBridgesSE3.besselJ0_hasDerivAt z).differentiableAt
    have hcomp : Differentiable ℂ (fun α : ℂ => besselJ0 (2 * α)) :=
      hJ.comp (differentiable_id.const_mul 2)
    exact (hcomp.pow 2).const_mul (-2 * (Real.pi : ℂ) ^ 2)⟩

/-- **Concrete Non-Vacuous Theorem 5 Germ-Tower Obstruction for `floquetTrace`:**
    Instantiates `theorem5_germ_tower_obstruction` to the exact Floquet discriminant
    `floquetTrace` over the genuine integral domain `EntireFun` equipped with the actual
    complex derivation `entireDiffRing` (`d/dα`, where `D(id) = 1`):
    for any regular 2-derivation germ ring `(R, Dk, Da)` at `κ₀ = 0` whose specialization
    `eval0 : R →+* EntireFun` maps `Dk²(Δ)` pointwise to `α ↦ ∂²Δ/∂κ₀²(0, α)`, if
    `besselJ0SqEntire` (`α ↦ -2 π² J₀(2 α)²`) does not lie in the Liouvillian tower over
    `K_S` in `EntireFun`, then `Δ` cannot lie in any regular Liouvillian tower over `K`. -/
theorem theorem5_floquetTrace_germ_tower_obstruction
    {R : Type*} [CommRing R]
    (K : Subring R) (K_S : Subring EntireFun)
    (Dk Da : DifferentialRing R)
    (eval0 : R →+* EntireFun)
    (hcomm : ∀ x, Dk.D (Da.D x) = Da.D (Dk.D x))
    (heval_Da : ∀ x, eval0 (Da.D x) = entireDiffRing.D (eval0 x))
    (hK_Dk : ∀ x ∈ K, Dk.D x ∈ K)
    (hK_eval : ∀ x ∈ K, eval0 x ∈ K_S)
    {Δ : R}
    (hspec : (eval0 (Dk.D (Dk.D Δ))).val =
      fun α : ℂ => iteratedDeriv 2 (fun κ₀ : ℂ => floquetTrace κ₀ α) 0)
    (hnonliouv : ¬ IsLiouvillianOver K_S entireDiffRing.D besselJ0SqEntire) :
    ¬ IsRegularLiouvillianOver K Dk Da eval0 Δ := by
  apply theorem5_germ_tower_obstruction K K_S Dk Da entireDiffRing eval0 hcomm heval_Da hK_Dk hK_eval
  have heq : eval0 (Dk.D (Dk.D Δ)) = besselJ0SqEntire := by
    apply Subtype.ext
    rw [hspec]
    exact funext DG26.ProofT5BesselDeriv.theorem5_bessel_second_deriv
  rwa [heq]

-- ============================================================================
-- BLOCK 2: Picard–Vessiot Differential-Algebraic Bridges (Kovacic Cases 1 & 2)
-- ============================================================================

/-- **Schrödinger-to-Riccati Bridge (Kovacic Case 1):**
    If `w''(z) = r(z) w(z)` with `w(z) ≠ 0`, then `ω := w'/w` satisfies the Riccati equation
    `ω'(z) + ω(z)² = r(z)`. -/
theorem schrodinger_to_riccati (r w : ℂ → ℂ) (z : ℂ)
    (hw0 : w z ≠ 0)
    (hw : DifferentiableAt ℂ w z)
    (hdw : DifferentiableAt ℂ (deriv w) z)
    (hode : deriv (deriv w) z = r z * w z) :
    let ω : ℂ → ℂ := fun t => deriv w t / w t
    deriv ω z + (ω z) ^ 2 = r z := by
  intro ω
  have hderiv : deriv ω z = (deriv (deriv w) z * w z - deriv w z * deriv w z) / (w z) ^ 2 :=
    (hdw.hasDerivAt.div hw.hasDerivAt hw0).deriv
  rw [hderiv, hode]
  dsimp only [ω]
  field_simp [hw0]
  ring

/-- **Second Symmetric Power Bridge (`L₃` for Products of Solutions):**
    If `w₁, w₂` are sufficiently differentiable near `z` and satisfy `w₁'' = r w₁` and
    `w₂'' = r w₂` on a neighborhood of `z`, then `y := w₁ * w₂` satisfies the third-order
    second symmetric power ODE `y'''(z) - 4 r(z) y'(z) - 2 r'(z) y(z) = 0`. -/
theorem schrodinger_product_satisfies_L3 (r w₁ w₂ : ℂ → ℂ) (z : ℂ)
    (hw₁ : ∀ᶠ t in nhds z, DifferentiableAt ℂ w₁ t)
    (hdw₁ : ∀ᶠ t in nhds z, DifferentiableAt ℂ (deriv w₁) t)
    (hw₂ : ∀ᶠ t in nhds z, DifferentiableAt ℂ w₂ t)
    (hdw₂ : ∀ᶠ t in nhds z, DifferentiableAt ℂ (deriv w₂) t)
    (hr : DifferentiableAt ℂ r z)
    (hode₁ : deriv (deriv w₁) =ᶠ[nhds z] (fun t => r t * w₁ t))
    (hode₂ : deriv (deriv w₂) =ᶠ[nhds z] (fun t => r t * w₂ t)) :
    let y : ℂ → ℂ := fun t => w₁ t * w₂ t
    deriv (deriv (deriv y)) z - 4 * r z * deriv y z - 2 * deriv r z * y z = 0 := by
  intro y
  have hy1_ev : deriv y =ᶠ[nhds z] (fun t => deriv w₁ t * w₂ t + w₁ t * deriv w₂ t) := by
    filter_upwards [hw₁, hw₂] with t ht₁ ht₂
    exact (ht₁.hasDerivAt.mul ht₂.hasDerivAt).deriv
  have hy2_ev : deriv (deriv y) =ᶠ[nhds z]
      (fun t => 2 * r t * (w₁ t * w₂ t) + 2 * (deriv w₁ t * deriv w₂ t)) := by
    have hderiv_eq := hy1_ev.deriv
    filter_upwards [hderiv_eq, hw₁, hdw₁, hw₂, hdw₂, hode₁, hode₂] with t ht h1 hd1 h2 hd2 ho1 ho2
    rw [ht]
    have hsum : HasDerivAt (fun s => deriv w₁ s * w₂ s + w₁ s * deriv w₂ s)
        ((deriv (deriv w₁) t * w₂ t + deriv w₁ t * deriv w₂ t) +
         (deriv w₁ t * deriv w₂ t + w₁ t * deriv (deriv w₂) t)) t :=
      (hd1.hasDerivAt.mul h2.hasDerivAt).add (h1.hasDerivAt.mul hd2.hasDerivAt)
    rw [hsum.deriv, ho1, ho2]
    ring
  have hw₁z := hw₁.self_of_nhds
  have hdw₁z := hdw₁.self_of_nhds
  have hw₂z := hw₂.self_of_nhds
  have hdw₂z := hdw₂.self_of_nhds
  have hode₁z : deriv (deriv w₁) z = r z * w₁ z := hode₁.self_of_nhds
  have hode₂z : deriv (deriv w₂) z = r z * w₂ z := hode₂.self_of_nhds
  have hy1z : deriv y z = deriv w₁ z * w₂ z + w₁ z * deriv w₂ z := hy1_ev.self_of_nhds
  have hy3_eq : deriv (deriv (deriv y)) z =
      deriv (fun t => 2 * r t * (w₁ t * w₂ t) + 2 * (deriv w₁ t * deriv w₂ t)) z :=
    hy2_ev.deriv_eq
  have hterm1 : HasDerivAt (fun t => 2 * r t * (w₁ t * w₂ t))
      ((2 * deriv r z) * (w₁ z * w₂ z) + (2 * r z) * (deriv w₁ z * w₂ z + w₁ z * deriv w₂ z)) z :=
    (hr.hasDerivAt.const_mul 2).mul (hw₁z.hasDerivAt.mul hw₂z.hasDerivAt)
  have hterm2 : HasDerivAt (fun t => 2 * (deriv w₁ t * deriv w₂ t))
      (2 * (deriv (deriv w₁) z * deriv w₂ z + deriv w₁ z * deriv (deriv w₂) z)) z :=
    (hdw₁z.hasDerivAt.mul hdw₂z.hasDerivAt).const_mul 2
  have hsum : HasDerivAt (fun t => 2 * r t * (w₁ t * w₂ t) + 2 * (deriv w₁ t * deriv w₂ t))
      (((2 * deriv r z) * (w₁ z * w₂ z) + (2 * r z) * (deriv w₁ z * w₂ z + w₁ z * deriv w₂ z)) +
       2 * (deriv (deriv w₁) z * deriv w₂ z + deriv w₁ z * deriv (deriv w₂) z)) z :=
    hterm1.add hterm2
  rw [hy3_eq, hsum.deriv, hode₁z, hode₂z, hy1z]
  dsimp only [y]
  ring

/-- **Logarithmic-Derivative Bridge for `L₃` (Kovacic Case 2):**
    If `y` satisfies `y'''(z) - 4 r(z) y'(z) - 2 r'(z) y(z) = 0` with `y(z) ≠ 0`, then
    `θ := y'/y` satisfies `θ''(z) + 3 θ(z) θ'(z) + θ(z)³ - 4 r(z) θ(z) - 2 r'(z) = 0`. -/
theorem L3_to_kovacicL3LogDeriv (r y : ℂ → ℂ) (z : ℂ)
    (hy0 : y z ≠ 0)
    (hy1 : ∀ᶠ t in nhds z, DifferentiableAt ℂ y t)
    (hy2 : ∀ᶠ t in nhds z, DifferentiableAt ℂ (deriv y) t)
    (hy3 : DifferentiableAt ℂ (deriv (deriv y)) z)
    (hL3 : deriv (deriv (deriv y)) z - 4 * r z * deriv y z - 2 * deriv r z * y z = 0) :
    let θ : ℂ → ℂ := fun t => deriv y t / y t
    deriv (deriv θ) z + 3 * θ z * deriv θ z + (θ z) ^ 3 - 4 * r z * θ z - 2 * deriv r z = 0 := by
  intro θ
  have hy_ne_ev : ∀ᶠ t in nhds z, y t ≠ 0 :=
    hy1.self_of_nhds.continuousAt.eventually_ne hy0
  have hθ1_ev : deriv θ =ᶠ[nhds z]
      (fun t => (deriv (deriv y) t * y t - deriv y t * deriv y t) / (y t) ^ 2) := by
    filter_upwards [hy1, hy2, hy_ne_ev] with t h1 h2 hne
    exact (h2.hasDerivAt.div h1.hasDerivAt hne).deriv
  have hy1z := hy1.self_of_nhds
  have hy2z := hy2.self_of_nhds
  have hθ1z : deriv θ z = (deriv (deriv y) z * y z - deriv y z * deriv y z) / (y z) ^ 2 :=
    hθ1_ev.self_of_nhds
  have hθ1_simp : deriv θ =ᶠ[nhds z]
      (fun t => deriv (deriv y) t / y t - (deriv y t / y t) ^ 2) := by
    filter_upwards [hθ1_ev, hy_ne_ev] with t ht hne
    rw [ht]
    field_simp [hne]
    ring
  have hpart1 : HasDerivAt (fun t => deriv (deriv y) t / y t)
      ((deriv (deriv (deriv y)) z * y z - deriv (deriv y) z * deriv y z) / (y z) ^ 2) z :=
    hy3.hasDerivAt.div hy1z.hasDerivAt hy0
  have hpart2 : HasDerivAt (fun t => (deriv y t / y t) ^ 2)
      (2 * (deriv y z / y z) ^ (2 - 1) *
        ((deriv (deriv y) z * y z - deriv y z * deriv y z) / (y z) ^ 2)) z := by
    have hdiv := hy2z.hasDerivAt.div hy1z.hasDerivAt hy0
    simpa [Nat.cast_ofNat] using hdiv.pow 2
  have hsub : HasDerivAt (fun t => deriv (deriv y) t / y t - (deriv y t / y t) ^ 2)
      ((deriv (deriv (deriv y)) z * y z - deriv (deriv y) z * deriv y z) / (y z) ^ 2 -
        2 * (deriv y z / y z) ^ (2 - 1) *
          ((deriv (deriv y) z * y z - deriv y z * deriv y z) / (y z) ^ 2)) z :=
    hpart1.sub hpart2
  have hθ2z : deriv (deriv θ) z =
      (deriv (deriv (deriv y)) z * y z - deriv (deriv y) z * deriv y z) / (y z) ^ 2 -
        2 * (deriv y z / y z) *
          ((deriv (deriv y) z * y z - deriv y z * deriv y z) / (y z) ^ 2) := by
    rw [hθ1_simp.deriv_eq, hsub.deriv]
    simp
  have hclear :
      (deriv (deriv θ) z + 3 * θ z * deriv θ z + (θ z) ^ 3 - 4 * r z * θ z - 2 * deriv r z) *
        (y z) ^ 3 =
      (deriv (deriv (deriv y)) z - 4 * r z * deriv y z - 2 * deriv r z * y z) * (y z) ^ 2 := by
    rw [hθ2z, hθ1z]
    dsimp only [θ]
    have hinv : y z * (y z)⁻¹ = 1 := mul_inv_cancel₀ hy0
    have hinv2 : y z ^ 2 * (y z)⁻¹ ^ 2 = 1 := by
      calc y z ^ 2 * (y z)⁻¹ ^ 2 = (y z * (y z)⁻¹) ^ 2 := by ring
        _ = 1 := by rw [hinv, one_pow]
    have hinv3 : y z ^ 3 * (y z)⁻¹ ^ 3 = 1 := by
      calc y z ^ 3 * (y z)⁻¹ ^ 3 = (y z * (y z)⁻¹) ^ 3 := by ring
        _ = 1 := by rw [hinv, one_pow]
    simp only [div_eq_mul_inv, mul_pow, inv_pow]
    linear_combination
      (deriv (deriv (deriv y)) z * y z ^ 2 - deriv (deriv y) z * deriv y z * y z) * hinv2 +
      (deriv (deriv y) z * deriv y z * y z - deriv y z ^ 3) * hinv3 +
      (deriv y z ^ 3) * hinv3 -
      (4 * r z * deriv y z * y z ^ 2) * hinv
  rw [hL3, zero_mul] at hclear
  exact (mul_eq_zero.mp hclear).resolve_right (pow_ne_zero 3 hy0)

/-- Helper: `kovacicL3LogDeriv r θ z` matches `deriv (deriv θ) z + ...`. -/
private lemma kovacicL3LogDeriv_eq_deriv (r θ : ℂ → ℂ) (z : ℂ) :
    kovacicL3LogDeriv r θ z =
      deriv (deriv θ) z + 3 * θ z * deriv θ z + (θ z) ^ 3 - 4 * r z * θ z - 2 * deriv r z := by
  unfold kovacicL3LogDeriv
  rw [iteratedDeriv_succ, iteratedDeriv_one]

/-- Helper: the set `{t : ℂ | t ≠ 0 ∧ Q.eval t ≠ 0}` is a neighborhood of every point in it. -/
private lemma eventually_ne_zero_and_eval_ne_zero (Q : Polynomial ℂ) {z : ℂ}
    (hz : z ≠ 0) (hQz : Q.eval z ≠ 0) :
    ∀ᶠ t in nhds z, t ≠ 0 ∧ Q.eval t ≠ 0 :=
  (continuousAt_id.eventually_ne hz).and ((Q.hasDerivAt z).continuousAt.eventually_ne hQz)

/-- Generic Case-1 bridge: if `r` admits no rational Riccati solution `P/Q ∈ ℂ(z)` on
    `ℂ \ ({0} ∪ Z(Q))`, then no solution `w` of `w'' = r w` admits a rational logarithmic
    derivative `w'/w = P/Q`. -/
private theorem no_rational_logDeriv_of_no_riccati (r : ℂ → ℂ)
    (hno : ¬ ∃ (P Q : Polynomial ℂ), Q ≠ 0 ∧
      ∀ z : ℂ, z ≠ 0 → Q.eval z ≠ 0 →
        deriv (fun w => P.eval w / Q.eval w) z + (P.eval z / Q.eval z) ^ 2 = r z) :
    ¬ ∃ (w : ℂ → ℂ) (P Q : Polynomial ℂ), Q ≠ 0 ∧
      ∀ z : ℂ, z ≠ 0 → Q.eval z ≠ 0 →
        w z ≠ 0 ∧ DifferentiableAt ℂ w z ∧ DifferentiableAt ℂ (deriv w) z ∧
        deriv (deriv w) z = r z * w z ∧
        deriv w z / w z = P.eval z / Q.eval z := by
  rintro ⟨w, P, Q, hQ, hsol⟩
  apply hno
  refine ⟨P, Q, hQ, fun z hz hQz => ?_⟩
  have hmem := eventually_ne_zero_and_eval_ne_zero Q hz hQz
  have hev : (fun t => P.eval t / Q.eval t) =ᶠ[nhds z] (fun t => deriv w t / w t) := by
    filter_upwards [hmem] with t ⟨ht0, hQt⟩
    exact (hsol t ht0 hQt).2.2.2.2.symm
  obtain ⟨hw0, hw, hdw, hode, hrat⟩ := hsol z hz hQz
  rw [hev.deriv_eq, ← hrat]
  exact schrodinger_to_riccati r w z hw0 hw hdw hode

/-- Generic Case-2 bridge: if `r` is differentiable away from `0` and admits no rational solution
    `θ = P/Q ∈ ℂ(z)` of `kovacicL3LogDeriv r θ = 0` on `ℂ \ ({0} ∪ Z(Q))`, then no product
    `y = w₁ * w₂` of two solutions of `w'' = r w` admits a rational logarithmic derivative
    `y'/y = P/Q`. -/
private theorem no_rational_sym2_logDeriv_of_no_L3 (r : ℂ → ℂ)
    (hr_diff : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ r z)
    (hno : ¬ ∃ (P Q : Polynomial ℂ), Q ≠ 0 ∧
      ∀ z : ℂ, z ≠ 0 → Q.eval z ≠ 0 →
        kovacicL3LogDeriv r (fun w => P.eval w / Q.eval w) z = 0) :
    ¬ ∃ (w₁ w₂ : ℂ → ℂ) (P Q : Polynomial ℂ), Q ≠ 0 ∧
      ∀ z : ℂ, z ≠ 0 → Q.eval z ≠ 0 →
        w₁ z * w₂ z ≠ 0 ∧
        DifferentiableAt ℂ w₁ z ∧ DifferentiableAt ℂ (deriv w₁) z ∧
        DifferentiableAt ℂ w₂ z ∧ DifferentiableAt ℂ (deriv w₂) z ∧
        deriv (deriv w₁) z = r z * w₁ z ∧
        deriv (deriv w₂) z = r z * w₂ z ∧
        deriv (fun t => w₁ t * w₂ t) z / (w₁ z * w₂ z) = P.eval z / Q.eval z := by
  rintro ⟨w₁, w₂, P, Q, hQ, hsol⟩
  apply hno
  refine ⟨P, Q, hQ, fun z hz hQz => ?_⟩
  set y : ℂ → ℂ := fun t => w₁ t * w₂ t
  set θ : ℂ → ℂ := fun t => deriv y t / y t
  have hmem := eventually_ne_zero_and_eval_ne_zero Q hz hQz
  have hw₁_ev : ∀ᶠ t in nhds z, DifferentiableAt ℂ w₁ t :=
    hmem.mono fun t ⟨ht0, hQt⟩ => (hsol t ht0 hQt).2.1
  have hdw₁_ev : ∀ᶠ t in nhds z, DifferentiableAt ℂ (deriv w₁) t :=
    hmem.mono fun t ⟨ht0, hQt⟩ => (hsol t ht0 hQt).2.2.1
  have hw₂_ev : ∀ᶠ t in nhds z, DifferentiableAt ℂ w₂ t :=
    hmem.mono fun t ⟨ht0, hQt⟩ => (hsol t ht0 hQt).2.2.2.1
  have hdw₂_ev : ∀ᶠ t in nhds z, DifferentiableAt ℂ (deriv w₂) t :=
    hmem.mono fun t ⟨ht0, hQt⟩ => (hsol t ht0 hQt).2.2.2.2.1
  have hode₁_ev : deriv (deriv w₁) =ᶠ[nhds z] (fun t => r t * w₁ t) :=
    hmem.mono fun t ⟨ht0, hQt⟩ => (hsol t ht0 hQt).2.2.2.2.2.1
  have hode₂_ev : deriv (deriv w₂) =ᶠ[nhds z] (fun t => r t * w₂ t) :=
    hmem.mono fun t ⟨ht0, hQt⟩ => (hsol t ht0 hQt).2.2.2.2.2.2.1
  have hL3 : deriv (deriv (deriv y)) z - 4 * r z * deriv y z - 2 * deriv r z * y z = 0 :=
    schrodinger_product_satisfies_L3 r w₁ w₂ z hw₁_ev hdw₁_ev hw₂_ev hdw₂_ev
      (hr_diff z hz) hode₁_ev hode₂_ev
  have hy1_ev : ∀ᶠ t in nhds z, DifferentiableAt ℂ y t := by
    filter_upwards [hw₁_ev, hw₂_ev] with t h1 h2
    exact h1.mul h2
  have hdy_ev : deriv y =ᶠ[nhds z] (fun t => deriv w₁ t * w₂ t + w₁ t * deriv w₂ t) := by
    filter_upwards [hw₁_ev, hw₂_ev] with t h1 h2
    exact (h1.hasDerivAt.mul h2.hasDerivAt).deriv
  have hy2_ev : ∀ᶠ t in nhds z, DifferentiableAt ℂ (deriv y) t := by
    have hmem_ev := (eventually_eventually_nhds.mpr hdy_ev)
    filter_upwards [hmem_ev, hw₁_ev, hdw₁_ev, hw₂_ev, hdw₂_ev] with t heqt h1 hd1 h2 hd2
    exact ((hd1.mul h2).add (h1.mul hd2)).congr_of_eventuallyEq heqt
  have hddy_ev : deriv (deriv y) =ᶠ[nhds z]
      (fun t => 2 * r t * (w₁ t * w₂ t) + 2 * (deriv w₁ t * deriv w₂ t)) := by
    have hdeq := hdy_ev.deriv
    filter_upwards [hdeq, hw₁_ev, hdw₁_ev, hw₂_ev, hdw₂_ev, hode₁_ev, hode₂_ev] with
      t ht h1 hd1 h2 hd2 ho1 ho2
    rw [ht]
    have hsum : HasDerivAt (fun s => deriv w₁ s * w₂ s + w₁ s * deriv w₂ s)
        ((deriv (deriv w₁) t * w₂ t + deriv w₁ t * deriv w₂ t) +
         (deriv w₁ t * deriv w₂ t + w₁ t * deriv (deriv w₂) t)) t :=
      (hd1.hasDerivAt.mul h2.hasDerivAt).add (h1.hasDerivAt.mul hd2.hasDerivAt)
    rw [hsum.deriv, ho1, ho2]
    ring
  have hy3 : DifferentiableAt ℂ (deriv (deriv y)) z := by
    have hdiff_rhs : DifferentiableAt ℂ
        (fun t => 2 * r t * (w₁ t * w₂ t) + 2 * (deriv w₁ t * deriv w₂ t)) z :=
      (((hr_diff z hz).const_mul 2).mul (hw₁_ev.self_of_nhds.mul hw₂_ev.self_of_nhds)).add
        ((hdw₁_ev.self_of_nhds.mul hdw₂_ev.self_of_nhds).const_mul 2)
    exact hdiff_rhs.congr_of_eventuallyEq hddy_ev
  have hy0 : y z ≠ 0 := (hsol z hz hQz).1
  have hθ_eq := L3_to_kovacicL3LogDeriv r y z hy0 hy1_ev hy2_ev hy3 hL3
  have hrat_ev : (fun t => P.eval t / Q.eval t) =ᶠ[nhds z] θ := by
    filter_upwards [hmem] with t ⟨ht0, hQt⟩
    exact (hsol t ht0 hQt).2.2.2.2.2.2.2.symm
  have hrat_z : P.eval z / Q.eval z = θ z := hrat_ev.self_of_nhds
  rw [kovacicL3LogDeriv_eq_deriv, hrat_ev.deriv.deriv_eq, hrat_ev.deriv_eq, hrat_z]
  exact hθ_eq

/-- `kovacicPotential κ₀ α` is complex-differentiable at every `z ≠ 0`. -/
private lemma differentiableAt_kovacicPotential (κ₀ α z : ℂ) (hz : z ≠ 0) :
    DifferentiableAt ℂ (kovacicPotential κ₀ α) z := by
  unfold kovacicPotential
  have hid : DifferentiableAt ℂ (fun w : ℂ => w) z := differentiableAt_id
  have h1 : DifferentiableAt ℂ (fun _ : ℂ => α ^ 2 / 4) z := differentiableAt_const _
  have h2 : DifferentiableAt ℂ (fun w : ℂ => α / (2 * w)) z :=
    (differentiableAt_const _).div (hid.const_mul 2) (mul_ne_zero two_ne_zero hz)
  have h3 : DifferentiableAt ℂ (fun w : ℂ => ((κ₀ ^ 2 - 1) / 4 + α ^ 2 / 2) / w ^ 2) z :=
    (differentiableAt_const _).div (hid.pow 2) (pow_ne_zero 2 hz)
  have h4 : DifferentiableAt ℂ (fun w : ℂ => α / (2 * w ^ 3)) z :=
    (differentiableAt_const _).div ((hid.pow 3).const_mul 2)
      (mul_ne_zero two_ne_zero (pow_ne_zero 3 hz))
  have h5 : DifferentiableAt ℂ (fun w : ℂ => α ^ 2 / (4 * w ^ 4)) z :=
    (differentiableAt_const _).div ((hid.pow 4).const_mul 4)
      (mul_ne_zero (by norm_num) (pow_ne_zero 4 hz))
  exact (((h1.sub h2).add h3).add h4).add h5

/-- `bessel0Potential` is complex-differentiable at every `x ≠ 0`. -/
private lemma differentiableAt_bessel0Potential (x : ℂ) (hx : x ≠ 0) :
    DifferentiableAt ℂ bessel0Potential x := by
  unfold bessel0Potential
  have hid : DifferentiableAt ℂ (fun w : ℂ => w) x := differentiableAt_id
  exact (differentiableAt_const _).sub
    ((differentiableAt_const _).div ((hid.pow 2).const_mul 4)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx)))

/-- **Theorem 1, Case 1 (Picard–Vessiot Bridge):**
    For every `κ₀ > 0` and `α ≠ 0`, no nonzero solution `w` of `w'' = kovacicPotential κ₀ α * w`
    admits a rational logarithmic derivative `w'/w = P/Q ∈ ℂ(z)`. -/
theorem theorem1_no_rational_logDeriv_solution (κ₀ α : ℝ) (hκ : 0 < κ₀) (hα : α ≠ 0) :
    ¬ ∃ (w : ℂ → ℂ) (P Q : Polynomial ℂ), Q ≠ 0 ∧
      ∀ z : ℂ, z ≠ 0 → Q.eval z ≠ 0 →
        w z ≠ 0 ∧ DifferentiableAt ℂ w z ∧ DifferentiableAt ℂ (deriv w) z ∧
        deriv (deriv w) z = kovacicPotential (κ₀ : ℂ) (α : ℂ) z * w z ∧
        deriv w z / w z = P.eval z / Q.eval z :=
  no_rational_logDeriv_of_no_riccati (kovacicPotential (κ₀ : ℂ) (α : ℂ))
    (DG26.ProofT1Case1.theorem1_case1_full κ₀ α hκ hα)

/-- **Theorem 5, Case 1 (Picard–Vessiot Bridge):**
    No nonzero solution `w` of the Bessel `ν = 0` Schrödinger equation `w'' = bessel0Potential * w`
    admits a rational logarithmic derivative `w'/w = P/Q ∈ ℂ(z)`. -/
theorem theorem5_no_rational_logDeriv_solution :
    ¬ ∃ (w : ℂ → ℂ) (P Q : Polynomial ℂ), Q ≠ 0 ∧
      ∀ z : ℂ, z ≠ 0 → Q.eval z ≠ 0 →
        w z ≠ 0 ∧ DifferentiableAt ℂ w z ∧ DifferentiableAt ℂ (deriv w) z ∧
        deriv (deriv w) z = bessel0Potential z * w z ∧
        deriv w z / w z = P.eval z / Q.eval z :=
  no_rational_logDeriv_of_no_riccati bessel0Potential
    DG26.ProofT5Case1.theorem5_case1_full

/-- **Theorem 1, Case 2 (Picard–Vessiot Second Symmetric Power Bridge):**
    For every `κ₀ > 0` and `α ≠ 0`, no nonzero product `y = w₁ w₂` of solutions of
    `w'' = kovacicPotential κ₀ α * w` admits a rational logarithmic derivative
    `y'/y = P/Q ∈ ℂ(z)`. -/
theorem theorem1_no_rational_sym2_logDeriv (κ₀ α : ℝ) (hκ : 0 < κ₀) (hα : α ≠ 0) :
    ¬ ∃ (w₁ w₂ : ℂ → ℂ) (P Q : Polynomial ℂ), Q ≠ 0 ∧
      ∀ z : ℂ, z ≠ 0 → Q.eval z ≠ 0 →
        w₁ z * w₂ z ≠ 0 ∧
        DifferentiableAt ℂ w₁ z ∧ DifferentiableAt ℂ (deriv w₁) z ∧
        DifferentiableAt ℂ w₂ z ∧ DifferentiableAt ℂ (deriv w₂) z ∧
        deriv (deriv w₁) z = kovacicPotential (κ₀ : ℂ) (α : ℂ) z * w₁ z ∧
        deriv (deriv w₂) z = kovacicPotential (κ₀ : ℂ) (α : ℂ) z * w₂ z ∧
        deriv (fun t => w₁ t * w₂ t) z / (w₁ z * w₂ z) = P.eval z / Q.eval z :=
  no_rational_sym2_logDeriv_of_no_L3 (kovacicPotential (κ₀ : ℂ) (α : ℂ))
    (fun z hz => differentiableAt_kovacicPotential (κ₀ : ℂ) (α : ℂ) z hz)
    (DG26.ProofT1Case2.theorem1_case2_full κ₀ α hκ hα)

/-- **Theorem 5, Case 2 (Picard–Vessiot Second Symmetric Power Bridge):**
    No nonzero product `y = w₁ w₂` of solutions of the Bessel `ν = 0` Schrödinger equation
    `w'' = bessel0Potential * w` admits a rational logarithmic derivative `y'/y = P/Q ∈ ℂ(z)`. -/
theorem theorem5_no_rational_sym2_logDeriv :
    ¬ ∃ (w₁ w₂ : ℂ → ℂ) (P Q : Polynomial ℂ), Q ≠ 0 ∧
      ∀ z : ℂ, z ≠ 0 → Q.eval z ≠ 0 →
        w₁ z * w₂ z ≠ 0 ∧
        DifferentiableAt ℂ w₁ z ∧ DifferentiableAt ℂ (deriv w₁) z ∧
        DifferentiableAt ℂ w₂ z ∧ DifferentiableAt ℂ (deriv w₂) z ∧
        deriv (deriv w₁) z = bessel0Potential z * w₁ z ∧
        deriv (deriv w₂) z = bessel0Potential z * w₂ z ∧
        deriv (fun t => w₁ t * w₂ t) z / (w₁ z * w₂ z) = P.eval z / Q.eval z :=
  no_rational_sym2_logDeriv_of_no_L3 bessel0Potential
    differentiableAt_bessel0Potential
    DG26.ProofT5Case2.theorem5_case2_full

-- Axiom audit for all exported theorems

end DG26.ProofCategoryBLiouvillian
