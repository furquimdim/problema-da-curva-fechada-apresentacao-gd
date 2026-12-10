import TheoremStatements
import KovacicCommon
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Complete Formal Proof of Theorem 1, Kovacic Case 1 (DG-26)

Proves the Case 1 Kovacic obstruction in `DG26.TheoremStatements.Theorem1_KovacicObstruction_Statement`:
for every `κ₀ > 0` and `α ≠ 0`, the Riccati equation `ω' + ω² = kovacicPotential κ₀ α` has
no rational solution `ω = P / Q ∈ ℂ(z)`.
-/

namespace DG26.ProofT1Case1

open DG26.TheoremStatements DG26.KovacicCommon Polynomial

/-- Numerator polynomial `N_r(z) = 4 z⁴ r(z)` of `kovacicPotential k a`. -/
noncomputable def kovacicNum (k a : ℂ) : Polynomial ℂ :=
  C (a ^ 2) * X ^ 4 - C (2 * a) * X ^ 3 + C (k ^ 2 - 1 + 2 * a ^ 2) * X ^ 2 +
    C (2 * a) * X + C (a ^ 2)

lemma kovacicPotential_eq_div (k a z : ℂ) (hz : z ≠ 0) :
    kovacicPotential k a z = (kovacicNum k a).eval z / (4 * z ^ 4) := by
  unfold kovacicPotential kovacicNum
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  have h4z : (4 : ℂ) * z ^ 4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 hz)
  rw [eq_div_iff h4z]
  have t1 : a / (2 * z) * (4 * z ^ 4) = 2 * a * z ^ 3 := by field_simp [hz]; ring
  have t2 : ((k ^ 2 - 1) / 4 + a ^ 2 / 2) / z ^ 2 * (4 * z ^ 4) =
      (k ^ 2 - 1 + 2 * a ^ 2) * z ^ 2 := by field_simp [hz]; ring
  have t3 : a / (2 * z ^ 3) * (4 * z ^ 4) = 2 * a * z := by field_simp [hz]; ring
  have t4 : a ^ 2 / (4 * z ^ 4) * (4 * z ^ 4) = a ^ 2 := by field_simp [hz]
  calc (a ^ 2 / 4 - a / (2 * z) + ((k ^ 2 - 1) / 4 + a ^ 2 / 2) / z ^ 2 +
        a / (2 * z ^ 3) + a ^ 2 / (4 * z ^ 4)) * (4 * z ^ 4)
      = a ^ 2 / 4 * (4 * z ^ 4) - a / (2 * z) * (4 * z ^ 4) +
        ((k ^ 2 - 1) / 4 + a ^ 2 / 2) / z ^ 2 * (4 * z ^ 4) +
        a / (2 * z ^ 3) * (4 * z ^ 4) + a ^ 2 / (4 * z ^ 4) * (4 * z ^ 4) := by ring
    _ = a ^ 2 * z ^ 4 - 2 * a * z ^ 3 + (k ^ 2 - 1 + 2 * a ^ 2) * z ^ 2 +
        2 * a * z + a ^ 2 := by rw [t1, t2, t3, t4]; ring

/-- Polynomial Riccati identity obtained by clearing denominators on `ℂ \ ({0} ∪ Z(Q))`. -/
private lemma riccati_poly_eq {k a : ℂ} {P Q : Polynomial ℂ} (hQ : Q ≠ 0)
    (hric : ∀ z : ℂ, z ≠ 0 → Q.eval z ≠ 0 →
      deriv (fun w => P.eval w / Q.eval w) z + (P.eval z / Q.eval z) ^ 2 =
        kovacicPotential k a z) :
    4 * X ^ 4 * (derivative P * Q - P * derivative Q + P ^ 2) = Q ^ 2 * kovacicNum k a := by
  set R : Polynomial ℂ :=
    4 * X ^ 4 * (derivative P * Q - P * derivative Q + P ^ 2) - Q ^ 2 * kovacicNum k a
  have hzero : ∀ z : ℂ, (X * Q * R).eval z = 0 := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    · by_cases hQz : Q.eval z = 0
      · simp [hQz]
      · have hderiv := (hasDerivAt_eval_div P Q hQz).deriv
        have h1 := hric z hz hQz
        rw [hderiv, kovacicPotential_eq_div k a z hz] at h1
        have hR : R.eval z = 0 := by
          simp only [R, eval_sub, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X]
          have h2 : ((derivative P).eval z * Q.eval z - P.eval z * (derivative Q).eval z +
              (P.eval z) ^ 2) / (Q.eval z) ^ 2 = (kovacicNum k a).eval z / (4 * z ^ 4) := by
            rw [← h1]
            field_simp [hQz]
          have h4z : (4 : ℂ) * z ^ 4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 hz)
          have hQ2 : (Q.eval z) ^ 2 ≠ 0 := pow_ne_zero 2 hQz
          have h3 := (div_eq_div_iff hQ2 h4z).mp h2
          linear_combination h3
        simp [hR]
  have hXQR : X * Q * R = 0 := Polynomial.funext (fun z => by simpa using hzero z)
  have hXQ : X * Q ≠ 0 := mul_ne_zero X_ne_zero hQ
  have hR0 : R = 0 := (mul_eq_zero.mp hXQR).resolve_left hXQ
  exact sub_eq_zero.mp hR0

/-- Reduce `(P, Q)` to a coprime pair preserving the polynomial Riccati identity. -/
private lemma reduce_coprime {k a : ℂ} {P Q : Polynomial ℂ} (hQ : Q ≠ 0)
    (heq : 4 * X ^ 4 * (derivative P * Q - P * derivative Q + P ^ 2) = Q ^ 2 * kovacicNum k a) :
    ∃ P₁ Q₁ : Polynomial ℂ, Q₁ ≠ 0 ∧ IsCoprime P₁ Q₁ ∧
      4 * X ^ 4 * (derivative P₁ * Q₁ - P₁ * derivative Q₁ + P₁ ^ 2) =
        Q₁ ^ 2 * kovacicNum k a := by
  obtain ⟨d, P₁, Q₁, hd, hQ₁_ne, hP₁, hQ₁, hcop⟩ := exists_coprime_div_gcd P Q hQ
  have heq₁ : 4 * X ^ 4 * (derivative P₁ * Q₁ - P₁ * derivative Q₁ + P₁ ^ 2) =
      Q₁ ^ 2 * kovacicNum k a := by
    have hderivP : derivative P = derivative d * P₁ + d * derivative P₁ := by
      rw [hP₁, derivative_mul]
    have hderivQ : derivative Q = derivative d * Q₁ + d * derivative Q₁ := by
      rw [hQ₁, derivative_mul]
    have hfac : d ^ 2 * (4 * X ^ 4 * (derivative P₁ * Q₁ - P₁ * derivative Q₁ + P₁ ^ 2)) =
        d ^ 2 * (Q₁ ^ 2 * kovacicNum k a) := by
      rw [hderivP, hderivQ, hP₁, hQ₁] at heq
      linear_combination heq
    exact mul_left_cancel₀ (pow_ne_zero 2 hd) hfac
  exact ⟨P₁, Q₁, hQ₁_ne, hcop, heq₁⟩

/-- Over `ℂ`, if `f ≠ 0` has only simple roots and every root of `f` is a root of `g`, then `f ∣ g`. -/
lemma dvd_of_simple_roots_subset :
    ∀ (n : ℕ) (f g : Polynomial ℂ), f.natDegree = n → f ≠ 0 →
      (∀ c : ℂ, f.eval c = 0 → (derivative f).eval c ≠ 0) →
      (∀ c : ℂ, f.eval c = 0 → g.eval c = 0) →
      f ∣ g := by
  intro n
  induction n with
  | zero =>
    intro f g hdeg hf _ _
    rw [eq_C_of_natDegree_eq_zero hdeg] at hf ⊢
    have hc : f.coeff 0 ≠ 0 := by simpa using hf
    exact ⟨C (f.coeff 0)⁻¹ * g, by
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, map_one, one_mul]⟩
  | succ n ih =>
    intro f g hdeg hf hsimp hsub
    have hdeg_pos : f.degree ≠ 0 := by
      rw [degree_eq_natDegree hf, hdeg]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root f hdeg_pos
    have hc_eval : f.eval c = 0 := hc
    have hfdvd : X - C c ∣ f := dvd_iff_isRoot.mpr hc
    have hgdvd : X - C c ∣ g := dvd_iff_isRoot.mpr (hsub c hc_eval)
    rcases hfdvd with ⟨f₁, hf₁⟩
    rcases hgdvd with ⟨g₁, hg₁⟩
    have hf₁_ne : f₁ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hf₁
      exact hf hf₁
    have hdeg₁ : f₁.natDegree = n := by
      have hXc : (X - C c : Polynomial ℂ).natDegree = 1 := natDegree_X_sub_C c
      have h1 : f.natDegree = 1 + f₁.natDegree := by
        rw [hf₁, natDegree_mul (X_sub_C_ne_zero c) hf₁_ne, hXc]
      omega
    have hderiv_f : derivative f = f₁ + (X - C c) * derivative f₁ := by
      rw [hf₁, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
    have hsimp₁ : ∀ d : ℂ, f₁.eval d = 0 → (derivative f₁).eval d ≠ 0 := by
      intro d hd
      have hfd : f.eval d = 0 := by rw [hf₁]; simp [hd]
      have hfp : (derivative f).eval d ≠ 0 := hsimp d hfd
      rw [hderiv_f] at hfp
      simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, hd, zero_add] at hfp
      exact right_ne_zero_of_mul hfp
    have hsub₁ : ∀ d : ℂ, f₁.eval d = 0 → g₁.eval d = 0 := by
      intro d hd
      have hfd : f.eval d = 0 := by rw [hf₁]; simp [hd]
      have hfp : (derivative f).eval d ≠ 0 := hsimp d hfd
      rw [hderiv_f] at hfp
      simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, hd, zero_add] at hfp
      have hdc : d - c ≠ 0 := left_ne_zero_of_mul hfp
      have hgd : g.eval d = 0 := hsub d hfd
      rw [hg₁] at hgd
      simp only [eval_mul, eval_sub, eval_X, eval_C] at hgd
      exact (mul_eq_zero.mp hgd).resolve_left hdc
    rcases ih f₁ g₁ hdeg₁ hf₁_ne hsimp₁ hsub₁ with ⟨q, hq⟩
    exact ⟨q, by rw [hg₁, hf₁, hq, mul_assoc]⟩

/-- Helper: `(p * q).coeff k = 0` if `p.natDegree + q.natDegree < k`. -/
private lemma mul_coeff_eq_zero_of_lt {p q : Polynomial ℂ} {k : ℕ}
    (h : p.natDegree + q.natDegree < k) : (p * q).coeff k = 0 := by
  by_cases hp : p = 0
  · simp [hp]
  · by_cases hq : q = 0
    · simp [hq]
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_mul_le h)

/-- Helper: the derivative of a degree-0 polynomial is `0`. -/
private lemma deriv_eq_zero_of_natDegree_eq_zero {p : Polynomial ℂ} (h : p.natDegree = 0) :
    derivative p = 0 := by
  rw [eq_C_of_natDegree_eq_zero h, derivative_C]

/-- Complete proof of Theorem 1, Kovacic Case 1: no rational Riccati solution exists
    for `kovacicPotential (κ₀ : ℂ) (α : ℂ)` whenever `κ₀ > 0` and `α ≠ 0`. -/
theorem theorem1_case1_full (κ₀ α : ℝ) (hκ : 0 < κ₀) (hα : α ≠ 0) :
    ¬ ∃ (P Q : Polynomial ℂ), Q ≠ 0 ∧
      ∀ z : ℂ, z ≠ 0 → Q.eval z ≠ 0 →
        deriv (fun w => P.eval w / Q.eval w) z + (P.eval z / Q.eval z) ^ 2 =
          kovacicPotential (κ₀ : ℂ) (α : ℂ) z := by
  rintro ⟨P_raw, Q_raw, hQ_raw, hric⟩
  set k : ℂ := (κ₀ : ℂ)
  set a : ℂ := (α : ℂ)
  have hk_ne : k ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hκ)
  have ha_ne : a ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  -- Step 1 & 2: Clear denominators and reduce to coprime (P, Q).
  have heq_raw := riccati_poly_eq hQ_raw hric
  obtain ⟨P, Q, hQ_ne, hcop, heq⟩ := reduce_coprime hQ_raw heq_raw
  -- Step 3: Factor Q = X ^ m * Q₀ with Q₀.eval 0 ≠ 0.
  obtain ⟨m, Q₀, hQ_fac, hQ₀_0⟩ := factor_out_X Q hQ_ne
  have hQ₀_ne : Q₀ ≠ 0 := by
    intro h0; rw [h0] at hQ₀_0; simp at hQ₀_0
  -- Every root c of Q₀ is nonzero, simple, and satisfies P.eval c = c^m * Q₀'.eval c.
  have hQ₀_root_ne0 : ∀ c : ℂ, Q₀.eval c = 0 → c ≠ 0 := by
    intro c hc h0; subst h0; exact hQ₀_0 hc
  have hP_ne0_at_Q₀_root : ∀ c : ℂ, Q₀.eval c = 0 → P.eval c ≠ 0 := by
    intro c hc hPc
    rcases hcop with ⟨u, v, huv⟩
    have h1 := congr_arg (eval c) huv
    have hQc : Q.eval c = 0 := by rw [hQ_fac]; simp [hc]
    simp [hPc, hQc] at h1
  have hQ₀_simple : ∀ c : ℂ, Q₀.eval c = 0 → (derivative Q₀).eval c ≠ 0 := by
    intro c hc hQ₀'c
    have hc_ne : c ≠ 0 := hQ₀_root_ne0 c hc
    have hQc : Q.eval c = 0 := by rw [hQ_fac]; simp [hc]
    have hQ'c : (derivative Q).eval c = 0 := by
      rw [hQ_fac, derivative_mul]
      simp [hc, hQ₀'c]
    have heval := congr_arg (eval c) heq
    simp only [eval_mul, eval_pow, eval_ofNat, eval_X, eval_add, eval_sub,
      hQc, hQ'c, mul_zero, sub_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0), zero_mul] at heval
    have hPc0 : P.eval c = 0 := by
      have h4c : (4 : ℂ) * c ^ 4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 hc_ne)
      exact pow_eq_zero ((mul_eq_zero.mp heval).resolve_left h4c)
    exact hP_ne0_at_Q₀_root c hc hPc0
  have hQ₀_sub : ∀ c : ℂ, Q₀.eval c = 0 → (P - X ^ m * derivative Q₀).eval c = 0 := by
    intro c hc
    have hc_ne : c ≠ 0 := hQ₀_root_ne0 c hc
    have hPc_ne : P.eval c ≠ 0 := hP_ne0_at_Q₀_root c hc
    have hQc : Q.eval c = 0 := by rw [hQ_fac]; simp [hc]
    have hQ'c : (derivative Q).eval c = c ^ m * (derivative Q₀).eval c := by
      rw [hQ_fac, derivative_mul]
      simp [hc]
    have heval := congr_arg (eval c) heq
    simp only [eval_mul, eval_pow, eval_ofNat, eval_X, eval_add, eval_sub,
      hQc, hQ'c, mul_zero, zero_sub, zero_pow (by norm_num : 2 ≠ 0), zero_mul] at heval
    have h4c : (4 : ℂ) * c ^ 4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 hc_ne)
    have hfac : -(P.eval c * (c ^ m * (derivative Q₀).eval c)) + (P.eval c) ^ 2 = 0 :=
      (mul_eq_zero.mp heval).resolve_left h4c
    have hfac2 : P.eval c * (P.eval c - c ^ m * (derivative Q₀).eval c) = 0 := by
      linear_combination hfac
    have hres := (mul_eq_zero.mp hfac2).resolve_left hPc_ne
    simpa [eval_sub, eval_mul, eval_pow, eval_X] using hres
  -- Hence Q₀ ∣ P - X ^ m * derivative Q₀, so P = S * Q₀ + X ^ m * derivative Q₀.
  have hdvd : Q₀ ∣ P - X ^ m * derivative Q₀ :=
    dvd_of_simple_roots_subset Q₀.natDegree Q₀ (P - X ^ m * derivative Q₀) rfl hQ₀_ne
      hQ₀_simple hQ₀_sub
  rcases hdvd with ⟨S, hS_eq⟩
  have hP_eq : P = S * Q₀ + X ^ m * derivative Q₀ := by
    linear_combination hS_eq
  -- Step 4: Substitute P and Q into heq and cancel Q₀.
  have heq2 : 4 * X ^ 4 * (X ^ (2 * m) * derivative (derivative Q₀) +
      2 * S * X ^ m * derivative Q₀ +
      (derivative S * X ^ m - S * derivative (X ^ m : Polynomial ℂ) + S ^ 2) * Q₀) =
      X ^ (2 * m) * Q₀ * kovacicNum k a := by
    have hmul : Q₀ * (4 * X ^ 4 * (X ^ (2 * m) * derivative (derivative Q₀) +
        2 * S * X ^ m * derivative Q₀ +
        (derivative S * X ^ m - S * derivative (X ^ m : Polynomial ℂ) + S ^ 2) * Q₀)) =
        Q₀ * (X ^ (2 * m) * Q₀ * kovacicNum k a) := by
      have hP' : derivative P = derivative S * Q₀ + S * derivative Q₀ +
          derivative (X ^ m : Polynomial ℂ) * derivative Q₀ +
          X ^ m * derivative (derivative Q₀) := by
        rw [hP_eq, derivative_add, derivative_mul, derivative_mul]
        ring
      have hQ' : derivative Q = derivative (X ^ m : Polynomial ℂ) * Q₀ + X ^ m * derivative Q₀ := by
        rw [hQ_fac, derivative_mul]
      have hX2m : (X ^ m : Polynomial ℂ) * X ^ m = X ^ (2 * m) := by
        rw [← pow_add, two_mul]
      rw [hP', hQ', hP_eq, hQ_fac] at heq
      linear_combination heq - (4 * X ^ 4 * Q₀ * derivative (derivative Q₀) -
        Q₀ ^ 2 * kovacicNum k a) * hX2m
    exact mul_left_cancel₀ hQ₀_ne hmul
  -- Step 5: Determine m = 2.
  have hNr0 : (kovacicNum k a).eval 0 = a ^ 2 := by
    unfold kovacicNum; simp
  have hm_eq : m = 2 := by
    have hS0 : m ≥ 1 → S.eval 0 ≠ 0 := by
      intro hm1 hS0
      have hP0 : P.eval 0 = 0 := by
        rw [hP_eq]
        simp [hS0, zero_pow (by omega : m ≠ 0)]
      have hQ0 : Q.eval 0 = 0 := by
        rw [hQ_fac]
        simp [zero_pow (by omega : m ≠ 0)]
      rcases hcop with ⟨u, v, huv⟩
      have h1 := congr_arg (eval 0) huv
      simp [hP0, hQ0] at h1
    by_cases hm0 : m = 0
    · subst hm0
      have h0 := congr_arg (eval 0) heq2
      simp [hNr0] at h0
      rcases h0 with h | h
      · exact absurd h hQ₀_0
      · exact absurd h ha_ne
    · by_cases hm1 : m = 1
      · subst hm1
        have hcancel : X ^ 2 * (4 * X ^ 2 * (X ^ 2 * derivative (derivative Q₀) +
            2 * S * X * derivative Q₀ +
            (derivative S * X - S * derivative (X ^ 1 : Polynomial ℂ) + S ^ 2) * Q₀)) =
            X ^ 2 * (Q₀ * kovacicNum k a) := by
          linear_combination heq2
        have h2 := mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero) hcancel
        have h0 := congr_arg (eval 0) h2
        simp [hNr0] at h0
        rcases h0 with h | h
        · exact absurd h hQ₀_0
        · exact absurd h ha_ne
      · by_cases hm2 : m = 2
        · exact hm2
        · -- m ≥ 3
          have hm3 : 3 ≤ m := by omega
          have hS0_ne : S.eval 0 ≠ 0 := hS0 (by omega)
          have hpow : (X ^ (2 * m) : Polynomial ℂ) = X ^ 4 * X ^ (2 * m - 4) := by
            rw [← pow_add]; congr 1; omega
          have hcancel : X ^ 4 * (4 * (X ^ (2 * m) * derivative (derivative Q₀) +
              2 * S * X ^ m * derivative Q₀ +
              (derivative S * X ^ m - S * derivative (X ^ m : Polynomial ℂ) + S ^ 2) * Q₀)) =
              X ^ 4 * (X ^ (2 * m - 4) * Q₀ * kovacicNum k a) := by
            calc X ^ 4 * (4 * (X ^ (2 * m) * derivative (derivative Q₀) +
                  2 * S * X ^ m * derivative Q₀ +
                  (derivative S * X ^ m - S * derivative (X ^ m : Polynomial ℂ) + S ^ 2) * Q₀))
                = 4 * X ^ 4 * (X ^ (2 * m) * derivative (derivative Q₀) +
                  2 * S * X ^ m * derivative Q₀ +
                  (derivative S * X ^ m - S * derivative (X ^ m : Polynomial ℂ) + S ^ 2) * Q₀) := by ring
              _ = X ^ (2 * m) * Q₀ * kovacicNum k a := heq2
              _ = X ^ 4 * (X ^ (2 * m - 4) * Q₀ * kovacicNum k a) := by rw [hpow]; ring
          have h2 := mul_left_cancel₀ (pow_ne_zero 4 X_ne_zero) hcancel
          have h0 := congr_arg (eval 0) h2
          have hdXm : (derivative (X ^ m : Polynomial ℂ)).eval 0 = 0 := by
            rw [derivative_X_pow]
            simp [zero_pow (by omega : m - 1 ≠ 0)]
          simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_ofNat, eval_X, hdXm,
            zero_pow (by omega : 2 * m ≠ 0), zero_pow (by omega : m ≠ 0),
            zero_pow (by omega : 2 * m - 4 ≠ 0), zero_mul, mul_zero, sub_zero, zero_add] at h0
          have hne : (4 : ℂ) * ((S.eval 0) ^ 2 * Q₀.eval 0) ≠ 0 :=
            mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hS0_ne) hQ₀_0)
          exact absurd h0 hne
  subst hm_eq
  -- Cancel X^4 from heq2 to obtain EQ3.
  have hS0_ne : S.eval 0 ≠ 0 := by
    intro hS0
    have hP0 : P.eval 0 = 0 := by rw [hP_eq]; simp [hS0]
    have hQ0 : Q.eval 0 = 0 := by rw [hQ_fac]; simp
    rcases hcop with ⟨u, v, huv⟩
    have h1 := congr_arg (eval 0) huv
    simp [hP0, hQ0] at h1
  have hS_ne : S ≠ 0 := by
    intro h0; rw [h0] at hS0_ne; simp at hS0_ne
  have heq3 : 4 * (X ^ 4 * derivative (derivative Q₀) + 2 * S * X ^ 2 * derivative Q₀ +
      (derivative S * X ^ 2 - 2 * S * X + S ^ 2) * Q₀) = Q₀ * kovacicNum k a := by
    have hdX2 : derivative (X ^ 2 : Polynomial ℂ) = 2 * X := by
      rw [derivative_X_pow]
      simp only [Nat.cast_ofNat, Nat.add_sub_cancel, pow_one, map_ofNat]
      norm_num
    rw [hdX2] at heq2
    have hcancel : X ^ 4 * (4 * (X ^ 4 * derivative (derivative Q₀) + 2 * S * X ^ 2 * derivative Q₀ +
        (derivative S * X ^ 2 - 2 * S * X + S ^ 2) * Q₀)) =
        X ^ 4 * (Q₀ * kovacicNum k a) := by
      linear_combination heq2
    exact mul_left_cancel₀ (pow_ne_zero 4 X_ne_zero) hcancel
  -- Step 6: Show S.natDegree ≤ 2 by comparing degrees in heq3.
  have hS_deg : S.natDegree ≤ 2 := by
    by_contra! hgt
    set s := S.natDegree
    set d := Q₀.natDegree
    have hNr_deg : (kovacicNum k a).natDegree ≤ 4 := by
      unfold kovacicNum
      compute_degree!
    have hRHS_deg : (Q₀ * kovacicNum k a).natDegree ≤ d + 4 := by
      calc (Q₀ * kovacicNum k a).natDegree
          ≤ d + (kovacicNum k a).natDegree := natDegree_mul_le
        _ ≤ d + 4 := Nat.add_le_add_left hNr_deg d
    -- Leading term on LHS is 4 * S^2 * Q₀ of degree 2*s + d ≥ d + 6 > d + 4.
    have hS2Q_deg : (4 * S ^ 2 * Q₀).natDegree = 2 * s + d := by
      rw [natDegree_mul (mul_ne_zero (by norm_num) (pow_ne_zero 2 hS_ne)) hQ₀_ne,
        natDegree_mul (by norm_num) (pow_ne_zero 2 hS_ne), natDegree_ofNat, zero_add,
        natDegree_pow]
    have hrest_deg : (4 * X ^ 4 * derivative (derivative Q₀) + 8 * S * X ^ 2 * derivative Q₀ +
        4 * (derivative S * X ^ 2 - 2 * S * X) * Q₀).natDegree < 2 * s + d := by
      have h1 : (4 * X ^ 4 * derivative (derivative Q₀)).natDegree < 2 * s + d := by
        have h1a : (derivative (derivative Q₀)).natDegree ≤ d := by
          have ha := natDegree_derivative_le (derivative Q₀)
          have hb := natDegree_derivative_le Q₀
          omega
        calc (4 * X ^ 4 * derivative (derivative Q₀)).natDegree
            ≤ (4 * X ^ 4 : Polynomial ℂ).natDegree + (derivative (derivative Q₀)).natDegree :=
              natDegree_mul_le
          _ ≤ 4 + d := by
              have h4x : (4 * X ^ 4 : Polynomial ℂ).natDegree ≤ 4 := by compute_degree!
              omega
          _ < 2 * s + d := by omega
      have h2 : (8 * S * X ^ 2 * derivative Q₀).natDegree < 2 * s + d := by
        have h2a : (derivative Q₀).natDegree ≤ d := by
          have := natDegree_derivative_le Q₀
          omega
        have h2b : (8 * S * X ^ 2 : Polynomial ℂ).natDegree ≤ s + 2 := by
          grw [natDegree_mul_le, natDegree_mul_le]
          have h8 : (8 : Polynomial ℂ).natDegree ≤ 0 := by compute_degree!
          have hx2 : (X ^ 2 : Polynomial ℂ).natDegree ≤ 2 := by compute_degree!
          omega
        calc (8 * S * X ^ 2 * derivative Q₀).natDegree
            ≤ (8 * S * X ^ 2 : Polynomial ℂ).natDegree + (derivative Q₀).natDegree := natDegree_mul_le
          _ ≤ (s + 2) + d := Nat.add_le_add h2b h2a
          _ < 2 * s + d := by omega
      have h3 : (4 * (derivative S * X ^ 2 - 2 * S * X) * Q₀).natDegree < 2 * s + d := by
        have h3a : (derivative S * X ^ 2).natDegree ≤ s + 1 := by
          grw [natDegree_mul_le]
          have := natDegree_derivative_le S
          have hx2 : (X ^ 2 : Polynomial ℂ).natDegree ≤ 2 := by compute_degree!
          omega
        have h3b : (2 * S * X).natDegree ≤ s + 1 := by
          grw [natDegree_mul_le, natDegree_mul_le]
          have h2 : (2 : Polynomial ℂ).natDegree ≤ 0 := by compute_degree!
          have hx : (X : Polynomial ℂ).natDegree ≤ 1 := by compute_degree!
          omega
        have h3c : (derivative S * X ^ 2 - 2 * S * X).natDegree ≤ s + 1 :=
          le_trans (natDegree_sub_le _ _) (max_le h3a h3b)
        calc (4 * (derivative S * X ^ 2 - 2 * S * X) * Q₀).natDegree
            ≤ (4 * (derivative S * X ^ 2 - 2 * S * X)).natDegree + d := natDegree_mul_le
          _ ≤ s + 1 + d := by grw [natDegree_mul_le]; simp; omega
          _ < 2 * s + d := by omega
      exact lt_of_le_of_lt (natDegree_add_le _ _)
        (max_lt (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt h1 h2)) h3)
    have hLHS_eq : 4 * (X ^ 4 * derivative (derivative Q₀) + 2 * S * X ^ 2 * derivative Q₀ +
        (derivative S * X ^ 2 - 2 * S * X + S ^ 2) * Q₀) =
        4 * S ^ 2 * Q₀ + (4 * X ^ 4 * derivative (derivative Q₀) + 8 * S * X ^ 2 * derivative Q₀ +
        4 * (derivative S * X ^ 2 - 2 * S * X) * Q₀) := by ring
    have hLHS_deg : (4 * (X ^ 4 * derivative (derivative Q₀) + 2 * S * X ^ 2 * derivative Q₀ +
        (derivative S * X ^ 2 - 2 * S * X + S ^ 2) * Q₀)).natDegree = 2 * s + d := by
      rw [hLHS_eq, natDegree_add_eq_left_of_natDegree_lt (by rw [hS2Q_deg]; exact hrest_deg),
        hS2Q_deg]
    rw [heq3] at hLHS_deg
    omega
  -- Step 7: Write S = C c₀ + C c₁ * X + C c₂ * X ^ 2 and extract coefficients.
  set c₀ := S.coeff 0
  set c₁ := S.coeff 1
  set c₂ := S.coeff 2
  have hS_form : S = C c₀ + C c₁ * X + C c₂ * X ^ 2 := by
    ext n
    rcases n with _ | _ | _ | n
    · simp [c₀]
    · simp [c₁]
    · simp [c₂]
    · have hgt : S.natDegree < n + 3 := by omega
      rw [coeff_eq_zero_of_natDegree_lt hgt]
      simp [coeff_X_pow]
  have hS'_form : derivative S = C c₁ + C (2 * c₂) * X := by
    rw [hS_form]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X, derivative_X_pow,
      zero_mul, zero_add, mul_one, Nat.cast_ofNat, pow_one, map_mul, map_ofNat]
    ring
  set D : Polynomial ℂ := 4 * (derivative S * X ^ 2 - 2 * S * X + S ^ 2) - kovacicNum k a
  have hD_form : D = C (4 * c₀ ^ 2 - a ^ 2) +
      C (8 * c₀ * (c₁ - 1) - 2 * a) * X +
      C (4 * (c₁ ^ 2 - c₁ + 2 * c₀ * c₂) - (k ^ 2 - 1 + 2 * a ^ 2)) * X ^ 2 +
      C (8 * c₁ * c₂ + 2 * a) * X ^ 3 +
      C (4 * c₂ ^ 2 - a ^ 2) * X ^ 4 := by
    unfold D kovacicNum
    rw [hS'_form, hS_form]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
    ring
  have hZ : 4 * X ^ 4 * derivative (derivative Q₀) + 8 * S * X ^ 2 * derivative Q₀ + D * Q₀ = 0 := by
    unfold D
    linear_combination heq3
  set d := Q₀.natDegree
  have hq0_ne : Q₀.coeff 0 ≠ 0 := by rwa [coeff_zero_eq_eval_zero]
  have hqd_ne : Q₀.coeff d ≠ 0 := leadingCoeff_ne_zero.mpr hQ₀_ne
  -- (7.1) coeff 0 of hZ gives 4 * c₀ ^ 2 = a ^ 2.
  have hc0_sq : 4 * c₀ ^ 2 - a ^ 2 = 0 := by
    have h0 := congr_arg (fun p => p.coeff 0) hZ
    rw [hD_form] at h0
    simp only [coeff_add, coeff_zero_eq_eval_zero, eval_mul, eval_pow, eval_ofNat, eval_X,
      eval_add, eval_C, eval_zero, zero_pow (by norm_num : 4 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
      zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_mul, add_zero, zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_right hQ₀_0
  -- (7.2) coeff 1 of hZ gives 8 * c₀ * (c₁ - 1) = 2 * a.
  have hc1_eq : 8 * c₀ * (c₁ - 1) - 2 * a = 0 := by
    have h1 := congr_arg (fun p => p.coeff 1) hZ
    rw [hD_form, hc0_sq, map_zero, zero_add] at h1
    have ht1 : (4 * X ^ 4 * derivative (derivative Q₀)).coeff 1 = 0 := by
      have : (4 * X ^ 4 * derivative (derivative Q₀)) = X ^ 4 * (4 * derivative (derivative Q₀)) := by ring
      rw [this, coeff_X_pow_mul']
      norm_num
    have ht2 : (8 * S * X ^ 2 * derivative Q₀).coeff 1 = 0 := by
      have : (8 * S * X ^ 2 * derivative Q₀) = X ^ 2 * (8 * S * derivative Q₀) := by ring
      rw [this, coeff_X_pow_mul']
      norm_num
    have ht3 : ((C (8 * c₀ * (c₁ - 1) - 2 * a) * X +
        C (4 * (c₁ ^ 2 - c₁ + 2 * c₀ * c₂) - (k ^ 2 - 1 + 2 * a ^ 2)) * X ^ 2 +
        C (8 * c₁ * c₂ + 2 * a) * X ^ 3 +
        C (4 * c₂ ^ 2 - a ^ 2) * X ^ 4) * Q₀).coeff 1 =
        (8 * c₀ * (c₁ - 1) - 2 * a) * Q₀.coeff 0 := by
      have hre : (C (8 * c₀ * (c₁ - 1) - 2 * a) * X +
          C (4 * (c₁ ^ 2 - c₁ + 2 * c₀ * c₂) - (k ^ 2 - 1 + 2 * a ^ 2)) * X ^ 2 +
          C (8 * c₁ * c₂ + 2 * a) * X ^ 3 +
          C (4 * c₂ ^ 2 - a ^ 2) * X ^ 4) * Q₀ =
          C (8 * c₀ * (c₁ - 1) - 2 * a) * (X * Q₀) +
          X ^ 2 * ((C (4 * (c₁ ^ 2 - c₁ + 2 * c₀ * c₂) - (k ^ 2 - 1 + 2 * a ^ 2)) +
            C (8 * c₁ * c₂ + 2 * a) * X + C (4 * c₂ ^ 2 - a ^ 2) * X ^ 2) * Q₀) := by ring
      rw [hre, coeff_add, coeff_C_mul, coeff_X_mul, coeff_X_pow_mul']
      norm_num
    simp only [coeff_add, coeff_zero, ht1, ht2, ht3, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_right hq0_ne
  -- (7.3) coeff (d + 4) of hZ gives 4 * c₂ ^ 2 = a ^ 2.
  have hc2_sq : 4 * c₂ ^ 2 - a ^ 2 = 0 := by
    have h4 := congr_arg (fun p => p.coeff (d + 4)) hZ
    rw [hD_form] at h4
    have ht1 : (4 * X ^ 4 * derivative (derivative Q₀)).coeff (d + 4) = 0 := by
      have : (4 * X ^ 4 * derivative (derivative Q₀)) = X ^ 4 * (4 * derivative (derivative Q₀)) := by ring
      rw [this, coeff_X_pow_mul]
      by_cases hd0 : d = 0
      · have hQ0' : derivative Q₀ = 0 := deriv_eq_zero_of_natDegree_eq_zero hd0
        simp [hQ0']
      · have hQ0'' : (derivative (derivative Q₀)).natDegree < d := by
          have ha := natDegree_derivative_le (derivative Q₀)
          have hb := natDegree_derivative_lt (p := Q₀) hd0
          omega
        rw [coeff_ofNat_mul, coeff_eq_zero_of_natDegree_lt hQ0'', mul_zero]
    have ht2 : (8 * S * X ^ 2 * derivative Q₀).coeff (d + 4) = 0 := by
      have : (8 * S * X ^ 2 * derivative Q₀) = X ^ 2 * (8 * S * derivative Q₀) := by ring
      rw [this, show d + 4 = (d + 2) + 2 by omega, coeff_X_pow_mul]
      by_cases hd0 : d = 0
      · have hQ0' : derivative Q₀ = 0 := deriv_eq_zero_of_natDegree_eq_zero hd0
        simp [hQ0']
      · have hd' : (derivative Q₀).natDegree < d := natDegree_derivative_lt hd0
        have hdeg8S : (8 * S).natDegree ≤ 2 := by
          grw [natDegree_mul_le]; simp [hS_deg]
        exact mul_coeff_eq_zero_of_lt (by omega)
    have ht3 : ((C (4 * c₀ ^ 2 - a ^ 2) +
        C (8 * c₀ * (c₁ - 1) - 2 * a) * X +
        C (4 * (c₁ ^ 2 - c₁ + 2 * c₀ * c₂) - (k ^ 2 - 1 + 2 * a ^ 2)) * X ^ 2 +
        C (8 * c₁ * c₂ + 2 * a) * X ^ 3 +
        C (4 * c₂ ^ 2 - a ^ 2) * X ^ 4) * Q₀).coeff (d + 4) =
        (4 * c₂ ^ 2 - a ^ 2) * Q₀.coeff d := by
      set D3 := C (4 * c₀ ^ 2 - a ^ 2) +
        C (8 * c₀ * (c₁ - 1) - 2 * a) * X +
        C (4 * (c₁ ^ 2 - c₁ + 2 * c₀ * c₂) - (k ^ 2 - 1 + 2 * a ^ 2)) * X ^ 2 +
        C (8 * c₁ * c₂ + 2 * a) * X ^ 3
      have hD3_deg : D3.natDegree ≤ 3 := by unfold D3; compute_degree!
      have hre : (D3 + C (4 * c₂ ^ 2 - a ^ 2) * X ^ 4) * Q₀ =
          D3 * Q₀ + C (4 * c₂ ^ 2 - a ^ 2) * (X ^ 4 * Q₀) := by ring
      rw [hre, coeff_add, mul_coeff_eq_zero_of_lt (by omega), zero_add,
        coeff_C_mul, coeff_X_pow_mul]
    simp only [coeff_add, coeff_zero, ht1, ht2, ht3, zero_add] at h4
    exact (mul_eq_zero.mp h4).resolve_right hqd_ne
  -- (7.4) coeff (d + 3) of hZ gives 8 * c₂ * d + 8 * c₁ * c₂ + 2 * a = 0.
  have hd_eq : 8 * c₂ * (d : ℂ) + 8 * c₁ * c₂ + 2 * a = 0 := by
    have h3 := congr_arg (fun p => p.coeff (d + 3)) hZ
    rw [hD_form, hc2_sq, map_zero, zero_mul, add_zero] at h3
    have ht1 : (4 * X ^ 4 * derivative (derivative Q₀)).coeff (d + 3) = 0 := by
      have : (4 * X ^ 4 * derivative (derivative Q₀)) = X ^ 4 * (4 * derivative (derivative Q₀)) := by ring
      rw [this]
      by_cases hd0 : d = 0
      · rw [hd0, coeff_X_pow_mul']
        norm_num
      · rw [show d + 3 = (d - 1) + 4 by omega, coeff_X_pow_mul, coeff_ofNat_mul]
        by_cases hd1 : d = 1
        · have hQ0'' : derivative (derivative Q₀) = 0 := by
            apply deriv_eq_zero_of_natDegree_eq_zero
            have := natDegree_derivative_lt (p := Q₀) hd0
            omega
          simp [hQ0'']
        · have hQ0'' : (derivative (derivative Q₀)).natDegree < d - 1 := by
            have h1 : (derivative Q₀).natDegree ≤ d - 1 := by
              have := natDegree_derivative_lt (p := Q₀) hd0
              omega
            by_cases hQ0' : (derivative Q₀).natDegree = 0
            · rw [deriv_eq_zero_of_natDegree_eq_zero hQ0']; simp; omega
            · have h2 := natDegree_derivative_lt hQ0'
              omega
          rw [coeff_eq_zero_of_natDegree_lt hQ0'', mul_zero]
    have ht2 : (8 * S * X ^ 2 * derivative Q₀).coeff (d + 3) =
        8 * c₂ * (d : ℂ) * Q₀.coeff d := by
      have hre : 8 * S * X ^ 2 * derivative Q₀ =
          (8 * (C c₀ + C c₁ * X) * X ^ 2) * derivative Q₀ +
          C (8 * c₂) * (X ^ 4 * derivative Q₀) := by
        rw [hS_form]; simp only [map_mul, map_ofNat]; ring
      rw [hre, coeff_add]
      have hpart1 : ((8 * (C c₀ + C c₁ * X) * X ^ 2) * derivative Q₀).coeff (d + 3) = 0 := by
        by_cases hd0 : d = 0
        · have hQ0' : derivative Q₀ = 0 := deriv_eq_zero_of_natDegree_eq_zero hd0
          simp [hQ0']
        · have hdegA : (8 * (C c₀ + C c₁ * X) * X ^ 2).natDegree ≤ 3 := by compute_degree!
          have hdegB : (derivative Q₀).natDegree < d := natDegree_derivative_lt hd0
          exact mul_coeff_eq_zero_of_lt (by omega)
      rw [hpart1, zero_add, coeff_C_mul]
      by_cases hd0 : d = 0
      · have hQ0' : derivative Q₀ = 0 := deriv_eq_zero_of_natDegree_eq_zero hd0
        simp [hd0, hQ0']
      · rw [show d + 3 = (d - 1) + 4 by omega, coeff_X_pow_mul, coeff_derivative]
        rw [show d - 1 + 1 = d by omega]
        have hd_cast : ((d - 1 : ℕ) : ℂ) + 1 = (d : ℂ) := by norm_cast; omega
        linear_combination 8 * c₂ * Q₀.coeff d * hd_cast
    have ht3 : ((C (4 * c₀ ^ 2 - a ^ 2) +
        C (8 * c₀ * (c₁ - 1) - 2 * a) * X +
        C (4 * (c₁ ^ 2 - c₁ + 2 * c₀ * c₂) - (k ^ 2 - 1 + 2 * a ^ 2)) * X ^ 2 +
        C (8 * c₁ * c₂ + 2 * a) * X ^ 3) * Q₀).coeff (d + 3) =
        (8 * c₁ * c₂ + 2 * a) * Q₀.coeff d := by
      set D2 := C (4 * c₀ ^ 2 - a ^ 2) +
        C (8 * c₀ * (c₁ - 1) - 2 * a) * X +
        C (4 * (c₁ ^ 2 - c₁ + 2 * c₀ * c₂) - (k ^ 2 - 1 + 2 * a ^ 2)) * X ^ 2
      have hD2_deg : D2.natDegree ≤ 2 := by unfold D2; compute_degree!
      have hre : (D2 + C (8 * c₁ * c₂ + 2 * a) * X ^ 3) * Q₀ =
          D2 * Q₀ + C (8 * c₁ * c₂ + 2 * a) * (X ^ 3 * Q₀) := by ring
      rw [hre, coeff_add, mul_coeff_eq_zero_of_lt (by omega), zero_add,
        coeff_C_mul, coeff_X_pow_mul]
    simp only [coeff_add, coeff_zero, ht1, ht2, ht3, zero_add] at h3
    have hfac : (8 * c₂ * (d : ℂ) + 8 * c₁ * c₂ + 2 * a) * Q₀.coeff d = 0 := by
      linear_combination h3
    exact (mul_eq_zero.mp hfac).resolve_right hqd_ne
  -- (7.5) Solve the 4 sign cases for (c₀, c₂) ∈ {±a/2}².
  have hc0_cases : c₀ = a / 2 ∨ c₀ = -a / 2 := by
    have h : (2 * c₀ - a) * (2 * c₀ + a) = 0 := by linear_combination hc0_sq
    rcases mul_eq_zero.mp h with h1 | h2
    · left; linear_combination h1 / 2
    · right; linear_combination h2 / 2
  have hc2_cases : c₂ = a / 2 ∨ c₂ = -a / 2 := by
    have h : (2 * c₂ - a) * (2 * c₂ + a) = 0 := by linear_combination hc2_sq
    rcases mul_eq_zero.mp h with h1 | h2
    · left; linear_combination h1 / 2
    · right; linear_combination h2 / 2
  have hnat_ne_neg : ∀ n : ℕ, (n : ℂ) + 1 ≠ 0 ∧ (n : ℂ) + 2 ≠ 0 := by
    intro n
    constructor
    · intro h
      have hre := congr_arg Complex.re h
      simp at hre
      linarith
    · intro h
      have hre := congr_arg Complex.re h
      simp at hre
      linarith
  have hfinal : d = 0 ∧ c₀ = -a / 2 ∧ c₁ = 1 / 2 ∧ c₂ = -a / 2 := by
    rcases hc0_cases with hc0 | hc0
    · -- c₀ = a / 2 => c₁ = 3 / 2
      have hc1 : c₁ = 3 / 2 := by
        rw [hc0] at hc1_eq
        have h : a * (4 * c₁ - 6) = 0 := by linear_combination hc1_eq
        have h2 := (mul_eq_zero.mp h).resolve_left ha_ne
        linear_combination h2 / 4
      rcases hc2_cases with hc2 | hc2
      · rw [hc1, hc2] at hd_eq
        have h : 4 * a * ((d : ℂ) + 2) = 0 := by linear_combination hd_eq
        have h2 := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) ha_ne)
        exact absurd h2 (hnat_ne_neg d).2
      · rw [hc1, hc2] at hd_eq
        have h : -4 * a * ((d : ℂ) + 1) = 0 := by linear_combination hd_eq
        have h2 := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) ha_ne)
        exact absurd h2 (hnat_ne_neg d).1
    · -- c₀ = -a / 2 => c₁ = 1 / 2
      have hc1 : c₁ = 1 / 2 := by
        rw [hc0] at hc1_eq
        have h : a * (-4 * c₁ + 2) = 0 := by linear_combination hc1_eq
        have h2 := (mul_eq_zero.mp h).resolve_left ha_ne
        linear_combination -h2 / 4
      rcases hc2_cases with hc2 | hc2
      · rw [hc1, hc2] at hd_eq
        have h : 4 * a * ((d : ℂ) + 1) = 0 := by linear_combination hd_eq
        have h2 := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) ha_ne)
        exact absurd h2 (hnat_ne_neg d).1
      · rw [hc1, hc2] at hd_eq
        have h : -4 * a * (d : ℂ) = 0 := by linear_combination hd_eq
        have h2 := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) ha_ne)
        have hd0 : d = 0 := Nat.cast_eq_zero.mp h2
        exact ⟨hd0, hc0, hc1, hc2⟩
  -- (7.6) Substitute d = 0 and (c₀, c₁, c₂) = (-a/2, 1/2, -a/2) into coeff 2 of hZ => k^2 = 0.
  rcases hfinal with ⟨hd0, hc0, hc1, hc2⟩
  have hQ₀_const : Q₀ = C (Q₀.coeff 0) := eq_C_of_natDegree_eq_zero hd0
  have hQ₀'0 : derivative Q₀ = 0 := deriv_eq_zero_of_natDegree_eq_zero hd0
  rw [hQ₀'0, derivative_zero, mul_zero, mul_zero, zero_add, zero_add] at hZ
  have hD_val : D = C (-k ^ 2) * X ^ 2 := by
    rw [hD_form, hc0, hc1, hc2]
    have h0 : 4 * (-a / 2) ^ 2 - a ^ 2 = 0 := by ring
    have h1 : 8 * (-a / 2) * (1 / 2 - 1) - 2 * a = 0 := by ring
    have h2 : 4 * ((1 / 2 : ℂ) ^ 2 - 1 / 2 + 2 * (-a / 2) * (-a / 2)) - (k ^ 2 - 1 + 2 * a ^ 2) =
        -k ^ 2 := by ring
    have h3 : 8 * (1 / 2 : ℂ) * (-a / 2) + 2 * a = 0 := by ring
    rw [h0, h1, h2, h3]
    simp
  rw [hD_val, hQ₀_const] at hZ
  have h2 := congr_arg (fun p => p.coeff 2) hZ
  have hmul_eq : C (-k ^ 2) * X ^ 2 * C (Q₀.coeff 0) = C (-k ^ 2 * Q₀.coeff 0) * X ^ 2 := by
    rw [map_mul]; ring
  rw [hmul_eq] at h2
  simp only [coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one, coeff_zero] at h2
  have hk2 : k ^ 2 = 0 := by
    have h := (mul_eq_zero.mp h2).resolve_right hq0_ne
    exact neg_eq_zero.mp h
  exact hk_ne (pow_eq_zero hk2)

end DG26.ProofT1Case1

