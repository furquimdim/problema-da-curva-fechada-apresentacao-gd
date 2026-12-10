import TheoremStatements
import KovacicCommon

/-!
# Complete Formal Proof of Theorem 5, Kovacic Case 1 (`bessel0Potential`)

Proves `theorem5_case1_full` directly against the immutable `TheoremStatements.lean` (`Statements/`)
using a purely algebraic polynomial reduction over `ℂ[X]`.
-/

namespace DG26.ProofT5Case1

open DG26.TheoremStatements DG26.KovacicCommon Polynomial

private lemma poly_riccati_identity (P Q : Polynomial ℂ) (hQ : Q ≠ 0)
    (h : ∀ x : ℂ, x ≠ 0 → Q.eval x ≠ 0 →
      deriv (fun w => P.eval w / Q.eval w) x + (P.eval x / Q.eval x) ^ 2 =
        bessel0Potential x) :
    (4 : Polynomial ℂ) * X ^ 2 * (derivative P * Q - P * derivative Q + P ^ 2) +
      (4 * X ^ 2 + 1) * Q ^ 2 = 0 := by
  set F : Polynomial ℂ :=
    (4 : Polynomial ℂ) * X ^ 2 * (derivative P * Q - P * derivative Q + P ^ 2) +
      (4 * X ^ 2 + 1) * Q ^ 2
  have hFXQ_eval : ∀ x : ℂ, (F * X * Q).eval x = 0 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hQx : Q.eval x = 0
      · simp [hQx]
      · have hderiv : deriv (fun w => P.eval w / Q.eval w) x =
            ((derivative P).eval x * Q.eval x - P.eval x * (derivative Q).eval x) /
              (Q.eval x) ^ 2 :=
          (hasDerivAt_eval_div P Q hQx).deriv
        have hric := h x hx hQx
        rw [hderiv, bessel0Potential] at hric
        have hF0 : F.eval x = 0 := by
          simp only [F, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_ofNat, eval_one]
          have h4 : (4 : ℂ) ≠ 0 := by norm_num
          field_simp [h4, hx, hQx] at hric
          linear_combination hric
        simp [hF0]
  have hFXQ : F * X * Q = 0 := Polynomial.funext (fun x => by simpa using hFXQ_eval x)
  have hFX : F * X = 0 := (mul_eq_zero.mp hFXQ).resolve_right hQ
  exact (mul_eq_zero.mp hFX).resolve_right X_ne_zero

private lemma coprime_riccati_reduction (P Q : Polynomial ℂ) (hQ : Q ≠ 0)
    (heq : (4 : Polynomial ℂ) * X ^ 2 * (derivative P * Q - P * derivative Q + P ^ 2) +
      (4 * X ^ 2 + 1) * Q ^ 2 = 0) :
    ∃ P₁ Q₁ : Polynomial ℂ, Q₁ ≠ 0 ∧ IsCoprime P₁ Q₁ ∧
      (4 : Polynomial ℂ) * X ^ 2 * (derivative P₁ * Q₁ - P₁ * derivative Q₁ + P₁ ^ 2) +
        (4 * X ^ 2 + 1) * Q₁ ^ 2 = 0 := by
  obtain ⟨g, P₁, Q₁, hg, hQ₁_ne, hP, hQ₁, hcop⟩ := exists_coprime_div_gcd P Q hQ
  have heq₁ : (4 : Polynomial ℂ) * X ^ 2 *
      (derivative P₁ * Q₁ - P₁ * derivative Q₁ + P₁ ^ 2) + (4 * X ^ 2 + 1) * Q₁ ^ 2 = 0 := by
    have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg
    apply mul_left_cancel₀ hg2
    rw [mul_zero]
    have heq' : (4 : Polynomial ℂ) * X ^ 2 *
        (derivative (g * P₁) * (g * Q₁) - (g * P₁) * derivative (g * Q₁) + (g * P₁) ^ 2) +
        (4 * X ^ 2 + 1) * (g * Q₁) ^ 2 = 0 := by
      rw [← hP, ← hQ₁]
      exact heq
    rw [derivative_mul, derivative_mul] at heq'
    linear_combination heq'
  exact ⟨P₁, Q₁, hQ₁_ne, hcop, heq₁⟩

private lemma reduced_ode_contradiction (Q₀ S : Polynomial ℂ)
    (hQ₀_ne : Q₀ ≠ 0) (hQ₀_0 : Q₀.eval 0 ≠ 0)
    (hode : (4 : Polynomial ℂ) * X ^ 2 * derivative (derivative Q₀) +
      8 * X * S * derivative Q₀ +
      (4 * X * derivative S - 4 * S + 4 * S ^ 2 + 4 * X ^ 2 + 1) * Q₀ = 0) :
    False := by
  -- Step 1: S.natDegree ≤ 1
  have hS_deg : S.natDegree ≤ 1 := by
    by_contra! hgt
    set s := S.natDegree
    set d := Q₀.natDegree
    have hS_ne : S ≠ 0 := by
      intro h
      simp [s, h] at hgt
    have hcoeff := congr_arg (fun p : Polynomial ℂ => p.coeff (2 * s + d)) hode
    simp only [coeff_zero, coeff_add] at hcoeff
    -- Show each non-leading term has natDegree < 2 * s + d
    have h1 : ((4 : Polynomial ℂ) * X ^ 2 * derivative (derivative Q₀)).coeff (2 * s + d) = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      have hdd1 := natDegree_derivative_le (derivative Q₀)
      have hdd2 := natDegree_derivative_le Q₀
      have h4x2 : ((4 : Polynomial ℂ) * X ^ 2).natDegree ≤ 2 := by compute_degree!
      calc ((4 : Polynomial ℂ) * X ^ 2 * derivative (derivative Q₀)).natDegree
          ≤ ((4 : Polynomial ℂ) * X ^ 2).natDegree + (derivative (derivative Q₀)).natDegree :=
            natDegree_mul_le
        _ ≤ 2 + d := by omega
        _ < 2 * s + d := by omega
    have h2 : ((8 : Polynomial ℂ) * X * S * derivative Q₀).coeff (2 * s + d) = 0 := by
      by_cases hd : d = 0
      · have hQ' : derivative Q₀ = 0 := by
          rw [eq_C_of_natDegree_eq_zero hd, derivative_C]
        simp [hQ']
      · apply coeff_eq_zero_of_natDegree_lt
        have hd' : (derivative Q₀).natDegree ≤ d - 1 := natDegree_derivative_le Q₀
        have h8x : ((8 : Polynomial ℂ) * X).natDegree ≤ 1 := by compute_degree!
        calc ((8 : Polynomial ℂ) * X * S * derivative Q₀).natDegree
            ≤ ((8 : Polynomial ℂ) * X * S).natDegree + (derivative Q₀).natDegree := natDegree_mul_le
          _ ≤ ((8 : Polynomial ℂ) * X).natDegree + S.natDegree + (derivative Q₀).natDegree := by
              have := natDegree_mul_le (p := (8 : Polynomial ℂ) * X) (q := S)
              omega
          _ ≤ 1 + s + (d - 1) := by omega
          _ < 2 * s + d := by omega
    -- Split the third term into (4 S^2) * Q₀ + rest * Q₀
    have hsplit : (4 * X * derivative S - 4 * S + 4 * S ^ 2 + 4 * X ^ 2 + 1) * Q₀ =
        (4 * S ^ 2 * Q₀) + (4 * X * derivative S - 4 * S + 4 * X ^ 2 + 1) * Q₀ := by ring
    rw [hsplit, coeff_add] at hcoeff
    have h3 : ((4 * X * derivative S - 4 * S + 4 * X ^ 2 + 1) * Q₀).coeff (2 * s + d) = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      have h4xs' : ((4 : Polynomial ℂ) * X * derivative S).natDegree ≤ s := by
        have hs' : (derivative S).natDegree ≤ s - 1 := natDegree_derivative_le S
        have h4x : ((4 : Polynomial ℂ) * X).natDegree ≤ 1 := by compute_degree!
        calc ((4 : Polynomial ℂ) * X * derivative S).natDegree
            ≤ ((4 : Polynomial ℂ) * X).natDegree + (derivative S).natDegree := natDegree_mul_le
          _ ≤ 1 + (s - 1) := by omega
          _ = s := by omega
      have h4s : ((4 : Polynomial ℂ) * S).natDegree ≤ s := by
        grw [natDegree_mul_le]; simp [s]
      have h4x2 : ((4 : Polynomial ℂ) * X ^ 2).natDegree ≤ 2 := by compute_degree!
      have hsum : (4 * X * derivative S - 4 * S + 4 * X ^ 2 + 1).natDegree < 2 * s := by
        have ha : (4 * X * derivative S - 4 * S).natDegree ≤ s :=
          (natDegree_sub_le _ _).trans (max_le h4xs' h4s)
        have hb : (4 * X * derivative S - 4 * S + 4 * X ^ 2).natDegree ≤ max s 2 :=
          (natDegree_add_le _ _).trans (max_le_max ha h4x2)
        have hc : (4 * X * derivative S - 4 * S + 4 * X ^ 2 + 1).natDegree ≤ max (max s 2) 0 :=
          (natDegree_add_le _ _).trans (max_le_max hb (by simp))
        omega
      calc ((4 * X * derivative S - 4 * S + 4 * X ^ 2 + 1) * Q₀).natDegree
          ≤ (4 * X * derivative S - 4 * S + 4 * X ^ 2 + 1).natDegree + Q₀.natDegree :=
            natDegree_mul_le
        _ < 2 * s + d := by omega
    rw [h1, h2, h3, zero_add, zero_add, add_zero] at hcoeff
    -- Leading term 4 * S^2 * Q₀
    have h4S2Q_deg : ((4 : Polynomial ℂ) * S ^ 2 * Q₀).natDegree = 2 * s + d := by
      have h4_ne : (4 : Polynomial ℂ) ≠ 0 := by norm_num
      have hS2_ne : S ^ 2 ≠ 0 := pow_ne_zero 2 hS_ne
      rw [natDegree_mul (mul_ne_zero h4_ne hS2_ne) hQ₀_ne,
          natDegree_mul h4_ne hS2_ne, natDegree_pow, natDegree_ofNat]
      omega
    have hlead : ((4 : Polynomial ℂ) * S ^ 2 * Q₀).coeff (2 * s + d) =
        4 * S.leadingCoeff ^ 2 * Q₀.leadingCoeff := by
      rw [← h4S2Q_deg, coeff_natDegree, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_pow,
        show (4 : Polynomial ℂ) = C 4 from rfl, leadingCoeff_C]
    rw [hlead] at hcoeff
    have h4 : (4 : ℂ) ≠ 0 := by norm_num
    have hSl : S.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hS_ne
    have hQl : Q₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ₀_ne
    exact mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 2 hSl)) hQl hcoeff
  -- Step 2: Write S = C a * X + C b and determine b = 1/2
  set a : ℂ := S.coeff 1
  set b : ℂ := S.coeff 0
  have hS_eq : S = C a * X + C b := Polynomial.eq_X_add_C_of_natDegree_le_one hS_deg
  have hb : b = 1 / 2 := by
    have hev0 := congr_arg (fun p : Polynomial ℂ => p.eval 0) hode
    simp only [hS_eq, eval_zero, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C,
      eval_ofNat, eval_one] at hev0
    have hfac : (2 * b - 1) ^ 2 * Q₀.eval 0 = 0 := by
      linear_combination hev0
    have h2b : (2 * b - 1) ^ 2 = 0 := (mul_eq_zero.mp hfac).resolve_right hQ₀_0
    have h2b0 : 2 * b - 1 = 0 := pow_eq_zero h2b
    linear_combination h2b0 / 2
  -- Step 3: Substitute S = C a * X + C (1/2) into hode
  have hS_sub : S = C a * X + C (1 / 2 : ℂ) := by rw [hS_eq, hb]
  have hS_deriv : derivative S = C a := by
    rw [hS_sub, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_X, mul_one, derivative_C, add_zero]
  have hode2 : (4 : Polynomial ℂ) * X ^ 2 * derivative (derivative Q₀) +
      8 * C a * X ^ 2 * derivative Q₀ + 4 * X * derivative Q₀ +
      4 * C (a ^ 2 + 1) * X ^ 2 * Q₀ + 4 * C a * X * Q₀ = 0 := by
    rw [hS_deriv, hS_sub] at hode
    have hC4 : (4 : Polynomial ℂ) * C (1 / 2 : ℂ) = 2 := by
      rw [show (4 : Polynomial ℂ) = C 4 from rfl, ← C_mul,
        show (4 : ℂ) * (1 / 2) = 2 by norm_num]
      rfl
    have hC4sq : (4 : Polynomial ℂ) * (C a * X + C (1 / 2 : ℂ)) ^ 2 =
        4 * C (a ^ 2) * X ^ 2 + 4 * C a * X + 1 := by
      have : (4 : Polynomial ℂ) * C (1 / 2 : ℂ) ^ 2 = 1 := by
        rw [show (4 : Polynomial ℂ) = C 4 from rfl, ← C_pow, ← C_mul]
        norm_num
      have hCa2 : C (a ^ 2) = C a ^ 2 := by rw [C_pow]
      rw [hCa2]
      linear_combination (2 * C a * X) * hC4 + this
    have hCa1 : C (a ^ 2 + 1) = C (a ^ 2) + 1 := by rw [map_add, map_one]
    rw [hCa1]
    linear_combination hode - Q₀ * hC4sq + (Q₀ - 2 * X * derivative Q₀) * hC4
  -- Step 4: Extract coeff at d + 2 to deduce a^2 + 1 = 0
  set d := Q₀.natDegree with hd_def
  have hQl : Q₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ₀_ne
  have ha2 : a ^ 2 + 1 = 0 := by
    have hc := congr_arg (fun p : Polynomial ℂ => p.coeff (d + 2)) hode2
    simp only [coeff_zero, coeff_add] at hc
    have h1 : ((4 : Polynomial ℂ) * X ^ 2 * derivative (derivative Q₀)).coeff (d + 2) = 0 := by
      by_cases hd0 : d = 0
      · have : derivative (derivative Q₀) = 0 := by
          rw [eq_C_of_natDegree_eq_zero (hd_def.symm.trans hd0), derivative_C, derivative_zero]
        simp [this]
      · have hdd2 : (derivative (derivative Q₀)).natDegree < d := by
          have h1' := natDegree_derivative_le Q₀
          have h2' := natDegree_derivative_le (derivative Q₀)
          omega
        apply coeff_eq_zero_of_natDegree_lt
        have h4x2 : ((4 : Polynomial ℂ) * X ^ 2).natDegree ≤ 2 := by compute_degree!
        calc ((4 : Polynomial ℂ) * X ^ 2 * derivative (derivative Q₀)).natDegree
            ≤ ((4 : Polynomial ℂ) * X ^ 2).natDegree + (derivative (derivative Q₀)).natDegree :=
              natDegree_mul_le
          _ < d + 2 := by omega
    have h2 : ((8 : Polynomial ℂ) * C a * X ^ 2 * derivative Q₀).coeff (d + 2) = 0 := by
      by_cases hd0 : d = 0
      · have : derivative Q₀ = 0 := by
          rw [eq_C_of_natDegree_eq_zero (hd_def.symm.trans hd0), derivative_C]
        simp [this]
      · apply coeff_eq_zero_of_natDegree_lt
        have hd' : (derivative Q₀).natDegree ≤ d - 1 := natDegree_derivative_le Q₀
        have h8ax2 : ((8 : Polynomial ℂ) * C a * X ^ 2).natDegree ≤ 2 := by compute_degree!
        calc ((8 : Polynomial ℂ) * C a * X ^ 2 * derivative Q₀).natDegree
            ≤ ((8 : Polynomial ℂ) * C a * X ^ 2).natDegree + (derivative Q₀).natDegree :=
              natDegree_mul_le
          _ ≤ 2 + (d - 1) := by omega
          _ < d + 2 := by omega
    have h3 : ((4 : Polynomial ℂ) * X * derivative Q₀).coeff (d + 2) = 0 := by
      rw [show (4 : Polynomial ℂ) * X * derivative Q₀ = C 4 * (X * derivative Q₀) by
            rw [show (4 : Polynomial ℂ) = C 4 from rfl]; ring,
        coeff_C_mul, coeff_X_mul, coeff_derivative]
      have : Q₀.coeff (d + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [this]
    have h4 : ((4 : Polynomial ℂ) * C (a ^ 2 + 1) * X ^ 2 * Q₀).coeff (d + 2) =
        4 * (a ^ 2 + 1) * Q₀.leadingCoeff := by
      rw [show (4 : Polynomial ℂ) * C (a ^ 2 + 1) * X ^ 2 * Q₀ =
          C (4 * (a ^ 2 + 1)) * (X ^ 2 * Q₀) by
            rw [show (4 : Polynomial ℂ) = C 4 from rfl, C_mul]; ring,
        coeff_C_mul, coeff_X_pow_mul, coeff_natDegree]
    have h5 : ((4 : Polynomial ℂ) * C a * X * Q₀).coeff (d + 2) = 0 := by
      rw [show (4 : Polynomial ℂ) * C a * X * Q₀ = C (4 * a) * (X * Q₀) by
            rw [show (4 : Polynomial ℂ) = C 4 from rfl, C_mul]; ring,
        coeff_C_mul, coeff_X_mul]
      have : Q₀.coeff (d + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [this]
    rw [h1, h2, h3, h4, h5] at hc
    simp only [zero_add, add_zero] at hc
    have h40 : (4 : ℂ) ≠ 0 := by norm_num
    have h4a : 4 * (a ^ 2 + 1) = 0 := (mul_eq_zero.mp hc).resolve_right hQl
    exact (mul_eq_zero.mp h4a).resolve_left h40
  -- Step 5: Substitute a^2 + 1 = 0 and extract coeff at d + 1 to get 4 a (2 d + 1) lead(Q₀) = 0
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0] at ha2
    norm_num at ha2
  rw [ha2, map_zero, mul_zero, zero_mul, zero_mul, add_zero] at hode2
  have hc1 := congr_arg (fun p : Polynomial ℂ => p.coeff (d + 1)) hode2
  simp only [coeff_zero, coeff_add] at hc1
  have k1 : ((4 : Polynomial ℂ) * X ^ 2 * derivative (derivative Q₀)).coeff (d + 1) = 0 := by
    rcases hd_cases : d with _ | d'
    · have hQ0 : Q₀.natDegree = 0 := hd_def.symm.trans hd_cases
      have : derivative (derivative Q₀) = 0 := by
        rw [eq_C_of_natDegree_eq_zero hQ0, derivative_C, derivative_zero]
      simp [this]
    · have hQ0 : Q₀.natDegree = d' + 1 := hd_def.symm.trans hd_cases
      rw [show (4 : Polynomial ℂ) * X ^ 2 * derivative (derivative Q₀) =
          C 4 * (X ^ 2 * derivative (derivative Q₀)) by
            rw [show (4 : Polynomial ℂ) = C 4 from rfl]; ring,
        coeff_C_mul, show d' + 1 + 1 = d' + 2 by omega, coeff_X_pow_mul,
        coeff_derivative, coeff_derivative]
      have : Q₀.coeff (d' + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [this]
  have k2 : ((8 : Polynomial ℂ) * C a * X ^ 2 * derivative Q₀).coeff (d + 1) =
      8 * a * (d : ℂ) * Q₀.leadingCoeff := by
    rcases hd_cases : d with _ | d'
    · have hQ0 : Q₀.natDegree = 0 := hd_def.symm.trans hd_cases
      have : derivative Q₀ = 0 := by rw [eq_C_of_natDegree_eq_zero hQ0, derivative_C]
      simp [this]
    · have hQ0 : Q₀.natDegree = d' + 1 := hd_def.symm.trans hd_cases
      rw [show (8 : Polynomial ℂ) * C a * X ^ 2 * derivative Q₀ =
          C (8 * a) * (X ^ 2 * derivative Q₀) by
            rw [show (8 : Polynomial ℂ) = C 8 from rfl, C_mul]; ring,
        coeff_C_mul, show d' + 1 + 1 = d' + 2 by omega, coeff_X_pow_mul, coeff_derivative]
      have hld : Q₀.coeff (d' + 1) = Q₀.leadingCoeff := by
        rw [← hQ0, coeff_natDegree]
      rw [hld]
      push_cast
      ring
  have k3 : ((4 : Polynomial ℂ) * X * derivative Q₀).coeff (d + 1) = 0 := by
    rw [show (4 : Polynomial ℂ) * X * derivative Q₀ = C 4 * (X * derivative Q₀) by
          rw [show (4 : Polynomial ℂ) = C 4 from rfl]; ring,
      coeff_C_mul, coeff_X_mul, coeff_derivative]
    have : Q₀.coeff (d + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [this]
  have k4 : ((4 : Polynomial ℂ) * C a * X * Q₀).coeff (d + 1) =
      4 * a * Q₀.leadingCoeff := by
    rw [show (4 : Polynomial ℂ) * C a * X * Q₀ = C (4 * a) * (X * Q₀) by
          rw [show (4 : Polynomial ℂ) = C 4 from rfl, C_mul]; ring,
      coeff_C_mul, coeff_X_mul, coeff_natDegree]
  rw [k1, k2, k3, k4] at hc1
  have hfac : 4 * a * ((2 * d + 1 : ℕ) : ℂ) * Q₀.leadingCoeff = 0 := by
    push_cast
    linear_combination hc1
  have h4a_ne : (4 : ℂ) * a ≠ 0 := mul_ne_zero (by norm_num) ha_ne
  have h2d1_ne : ((2 * d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero (mul_ne_zero h4a_ne h2d1_ne) hQl hfac

/-- **Theorem 5, Kovacic Case 1 (`bessel0Potential`):**
    There is no rational Riccati solution `P / Q ∈ ℂ(x)` to
    `w' + w² = -1 - 1 / (4 x²)` on `ℂ \ ({0} ∪ Z(Q))`. -/
theorem theorem5_case1_full :
    ¬ ∃ (P Q : Polynomial ℂ), Q ≠ 0 ∧
      ∀ x : ℂ, x ≠ 0 → Q.eval x ≠ 0 →
        deriv (fun w => P.eval w / Q.eval w) x + (P.eval x / Q.eval x) ^ 2 =
          bessel0Potential x := by
  rintro ⟨P, Q, hQ, hric⟩
  have heq := poly_riccati_identity P Q hQ hric
  obtain ⟨P₁, Q₁, hQ₁_ne, hcop, heq₁⟩ := coprime_riccati_reduction P Q hQ heq
  -- Evaluate heq₁ at 0 to obtain X ∣ Q₁
  have hQ₁_0 : Q₁.eval 0 = 0 := by
    have h0 := congr_arg (fun p : Polynomial ℂ => p.eval 0) heq₁
    simp only [eval_zero, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_ofNat,
      eval_one] at h0
    have hsq : (Q₁.eval 0) ^ 2 = 0 := by linear_combination h0
    exact pow_eq_zero hsq
  have hX_dvd_Q₁ : X ∣ Q₁ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero Q₁).trans hQ₁_0)
  obtain ⟨Q₀, hQ₁_eq⟩ := hX_dvd_Q₁
  have hQ₀_ne : Q₀ ≠ 0 := fun h => hQ₁_ne (by rw [hQ₁_eq, h, mul_zero])
  -- Cancel X^2 from heq₁
  have heq₂ : (4 : Polynomial ℂ) * X * derivative P₁ * Q₀ - 4 * P₁ * Q₀ -
      4 * X * P₁ * derivative Q₀ + 4 * P₁ ^ 2 + (4 * X ^ 2 + 1) * Q₀ ^ 2 = 0 := by
    have hX2_ne : (X : Polynomial ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 X_ne_zero
    apply mul_left_cancel₀ hX2_ne
    rw [mul_zero]
    rw [hQ₁_eq, derivative_mul, derivative_X, one_mul] at heq₁
    linear_combination heq₁
  -- From IsCoprime P₁ (X * Q₀), deduce P₁(0) ≠ 0 and IsCoprime P₁ Q₀
  rw [hQ₁_eq] at hcop
  have hcop_X : IsCoprime P₁ X := hcop.of_mul_right_left
  have hcop_Q₀ : IsCoprime P₁ Q₀ := hcop.of_mul_right_right
  have hP₁_0 : P₁.eval 0 ≠ 0 := by
    rcases hcop_X with ⟨u, v, huv⟩
    intro h0
    have hv := congr_arg (fun p : Polynomial ℂ => p.eval 0) huv
    simp [h0] at hv
  -- Evaluate heq₂ at 0 to obtain Q₀(0) = 2 P₁(0) ≠ 0
  have hQ₀_0 : Q₀.eval 0 ≠ 0 := by
    have h0 := congr_arg (fun p : Polynomial ℂ => p.eval 0) heq₂
    simp only [eval_zero, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_ofNat,
      eval_one] at h0
    have hsq : (2 * P₁.eval 0 - Q₀.eval 0) ^ 2 = 0 := by linear_combination h0
    have hlin : 2 * P₁.eval 0 - Q₀.eval 0 = 0 := pow_eq_zero hsq
    intro hq0
    rw [hq0, sub_zero] at hlin
    exact mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hP₁_0 hlin
  -- From heq₂, Q₀ ∣ 4 * P₁ * (P₁ - X * derivative Q₀), hence Q₀ ∣ P₁ - X * derivative Q₀
  have hQ₀_dvd : Q₀ ∣ P₁ - X * derivative Q₀ := by
    have hdvd_mul : Q₀ ∣ (4 : Polynomial ℂ) * P₁ * (P₁ - X * derivative Q₀) := by
      refine ⟨4 * P₁ - 4 * X * derivative P₁ - (4 * X ^ 2 + 1) * Q₀, ?_⟩
      linear_combination heq₂
    have hcop_4P₁ : IsCoprime Q₀ ((4 : Polynomial ℂ) * P₁) := by
      rcases hcop_Q₀ with ⟨u, v, huv⟩
      refine ⟨v, C (1 / 4 : ℂ) * u, ?_⟩
      have h4inv : C (1 / 4 : ℂ) * (4 : Polynomial ℂ) = 1 := by
        rw [show (4 : Polynomial ℂ) = C 4 from rfl, ← C_mul]
        norm_num
      linear_combination huv + (u * P₁) * h4inv
    exact hcop_4P₁.dvd_of_dvd_mul_left hdvd_mul
  obtain ⟨S, hS_eq⟩ := hQ₀_dvd
  have hP₁_eq : P₁ = X * derivative Q₀ + S * Q₀ := by linear_combination hS_eq
  -- Substitute P₁ = X * Q₀' + S * Q₀ into heq₂ and cancel Q₀
  have hode : (4 : Polynomial ℂ) * X ^ 2 * derivative (derivative Q₀) +
      8 * X * S * derivative Q₀ +
      (4 * X * derivative S - 4 * S + 4 * S ^ 2 + 4 * X ^ 2 + 1) * Q₀ = 0 := by
    apply mul_left_cancel₀ hQ₀_ne
    rw [mul_zero]
    rw [hP₁_eq, derivative_add, derivative_mul, derivative_X, one_mul, derivative_mul] at heq₂
    linear_combination heq₂
  exact reduced_ode_contradiction Q₀ S hQ₀_ne hQ₀_0 hode


end DG26.ProofT5Case1
