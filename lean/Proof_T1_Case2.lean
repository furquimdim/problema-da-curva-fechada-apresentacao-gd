import TheoremStatements
import KovacicCommon
import Proof_T1_Case1

/-!
# Complete Formal Proof of Theorem 1, Kovacic Case 2 (DG-26)

Proves the Case 2 Kovacic obstruction in `DG26.TheoremStatements.Theorem1_KovacicObstruction_Statement`:
for every `κ₀ > 0` and `α ≠ 0`, the logarithmic-derivative second symmetric power equation
`kovacicL3LogDeriv (kovacicPotential κ₀ α) θ = 0` has no rational solution `θ = P / Q ∈ ℂ(z)`.
-/

namespace DG26.ProofT1Case2

open DG26.TheoremStatements DG26.KovacicCommon DG26.ProofT1Case1 Polynomial

/-- Numerator polynomial `M_r(z) = 2 z⁵ r'(z)` of `2 * deriv (kovacicPotential k a)`. -/
private noncomputable def kovacicDerivNum2 (k a : ℂ) : Polynomial ℂ :=
  C a * X ^ 3 - C (k ^ 2 - 1 + 2 * a ^ 2) * X ^ 2 - C (3 * a) * X - C (2 * a ^ 2)

private lemma deriv_kovacicNum (k a : ℂ) :
    derivative (kovacicNum k a) =
      C (4 * a ^ 2) * X ^ 3 - C (6 * a) * X ^ 2 + C (2 * (k ^ 2 - 1 + 2 * a ^ 2)) * X +
        C (2 * a) := by
  unfold kovacicNum
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X,
    derivative_X_pow, zero_mul, zero_add, add_zero, mul_one, Nat.cast_ofNat, pow_one]
  simp only [map_mul, map_ofNat, map_add, map_sub, map_pow, map_one]
  ring

private lemma deriv_kovacicPotential_eq_div (k a z : ℂ) (hz : z ≠ 0) :
    2 * deriv (kovacicPotential k a) z = (kovacicDerivNum2 k a).eval z / z ^ 5 := by
  have hev : kovacicPotential k a =ᶠ[nhds z] fun w => (kovacicNum k a).eval w / (4 * w ^ 4) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact kovacicPotential_eq_div k a w hw
  rw [hev.deriv_eq]
  have hd_num : HasDerivAt (fun w => (kovacicNum k a).eval w)
      ((derivative (kovacicNum k a)).eval z) z := (kovacicNum k a).hasDerivAt z
  have hd_den : HasDerivAt (fun w : ℂ => 4 * w ^ 4) (4 * (4 * z ^ 3)) z := by
    have h1 := (hasDerivAt_pow 4 z).const_mul (4 : ℂ)
    simpa [Nat.cast_ofNat] using h1
  have h4z : (4 : ℂ) * z ^ 4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 hz)
  have hd : deriv (fun w => (kovacicNum k a).eval w / (4 * w ^ 4)) z =
      ((derivative (kovacicNum k a)).eval z * (4 * z ^ 4) -
        (kovacicNum k a).eval z * (4 * (4 * z ^ 3))) / (4 * z ^ 4) ^ 2 :=
    (hd_num.div hd_den h4z).deriv
  rw [hd, deriv_kovacicNum]
  unfold kovacicNum kovacicDerivNum2
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  field_simp [hz]
  ring

/-- Polynomial L3 identity obtained by clearing denominators on `ℂ \ ({0} ∪ Z(Q))`. -/
private lemma l3_poly_eq {k a : ℂ} {P Q : Polynomial ℂ} (hQ : Q ≠ 0)
    (hl3 : ∀ z : ℂ, z ≠ 0 → Q.eval z ≠ 0 →
      kovacicL3LogDeriv (kovacicPotential k a) (fun w => P.eval w / Q.eval w) z = 0) :
    X ^ 5 * l3PolyNum P Q = Q ^ 2 * (X * kovacicNum k a * P + kovacicDerivNum2 k a * Q) := by
  set R : Polynomial ℂ :=
    X ^ 5 * l3PolyNum P Q - Q ^ 2 * (X * kovacicNum k a * P + kovacicDerivNum2 k a * Q)
  have hzero : ∀ z : ℂ, (X * Q * R).eval z = 0 := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    · by_cases hQz : Q.eval z = 0
      · simp [hQz]
      · have h1 := hl3 z hz hQz
        unfold kovacicL3LogDeriv at h1
        have hderiv1 : deriv (fun w => P.eval w / Q.eval w) z =
            ((derivative P).eval z * Q.eval z - P.eval z * (derivative Q).eval z) /
              (Q.eval z) ^ 2 :=
          ((P.hasDerivAt z).div (Q.hasDerivAt z) hQz).deriv
        have hderiv2 := iteratedDeriv_two_div_poly P Q hQz
        have hr := kovacicPotential_eq_div k a z hz
        have hr' := deriv_kovacicPotential_eq_div k a z hz
        rw [hderiv2, hderiv1, hr, hr'] at h1
        have hR : R.eval z = 0 := by
          simp only [R, l3PolyNum, eval_sub, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X]
          have h4r : 4 * ((kovacicNum k a).eval z / (4 * z ^ 4)) =
              (kovacicNum k a).eval z / z ^ 4 := by
            have h4 : (4 : ℂ) ≠ 0 := by norm_num
            field_simp [hz, h4]; ring
          rw [h4r] at h1
          have hmul : (z ^ 5 * (Q.eval z) ^ 3) *
              (((derivative (derivative P)).eval z * (Q.eval z) ^ 2 -
                  2 * (derivative P).eval z * (derivative Q).eval z * Q.eval z -
                  P.eval z * (derivative (derivative Q)).eval z * Q.eval z +
                  2 * P.eval z * ((derivative Q).eval z) ^ 2) / (Q.eval z) ^ 3 +
                3 * (P.eval z / Q.eval z) *
                  (((derivative P).eval z * Q.eval z - P.eval z * (derivative Q).eval z) /
                    (Q.eval z) ^ 2) +
                (P.eval z / Q.eval z) ^ 3 -
                (kovacicNum k a).eval z / z ^ 4 * (P.eval z / Q.eval z) -
                (kovacicDerivNum2 k a).eval z / z ^ 5) = 0 := by
            rw [h1, mul_zero]
          have hQ3 : (Q.eval z) ^ 3 ≠ 0 := pow_ne_zero 3 hQz
          have hz5 : z ^ 5 ≠ 0 := pow_ne_zero 5 hz
          have hz4 : z ^ 4 ≠ 0 := pow_ne_zero 4 hz
          have hQ2 : (Q.eval z) ^ 2 ≠ 0 := pow_ne_zero 2 hQz
          have t1 : (z ^ 5 * (Q.eval z) ^ 3) *
              (((derivative (derivative P)).eval z * (Q.eval z) ^ 2 -
                  2 * (derivative P).eval z * (derivative Q).eval z * Q.eval z -
                  P.eval z * (derivative (derivative Q)).eval z * Q.eval z +
                  2 * P.eval z * ((derivative Q).eval z) ^ 2) / (Q.eval z) ^ 3) =
              z ^ 5 * ((derivative (derivative P)).eval z * (Q.eval z) ^ 2 -
                  2 * (derivative P).eval z * (derivative Q).eval z * Q.eval z -
                  P.eval z * (derivative (derivative Q)).eval z * Q.eval z +
                  2 * P.eval z * ((derivative Q).eval z) ^ 2) := by
            field_simp [hQ3]; ring
          have t2 : (z ^ 5 * (Q.eval z) ^ 3) *
              (3 * (P.eval z / Q.eval z) *
                (((derivative P).eval z * Q.eval z - P.eval z * (derivative Q).eval z) /
                  (Q.eval z) ^ 2)) =
              z ^ 5 * (3 * P.eval z * (derivative P).eval z * Q.eval z -
                3 * (P.eval z) ^ 2 * (derivative Q).eval z) := by
            field_simp [hQz, hQ2]; ring
          have t3 : (z ^ 5 * (Q.eval z) ^ 3) * (P.eval z / Q.eval z) ^ 3 =
              z ^ 5 * (P.eval z) ^ 3 := by
            field_simp [hQz]; ring
          have t4 : (z ^ 5 * (Q.eval z) ^ 3) *
              ((kovacicNum k a).eval z / z ^ 4 * (P.eval z / Q.eval z)) =
              (Q.eval z) ^ 2 * (z * (kovacicNum k a).eval z * P.eval z) := by
            field_simp [hz, hQz, hz4]; ring
          have t5 : (z ^ 5 * (Q.eval z) ^ 3) * ((kovacicDerivNum2 k a).eval z / z ^ 5) =
              (Q.eval z) ^ 2 * ((kovacicDerivNum2 k a).eval z * Q.eval z) := by
            field_simp [hz5]; ring
          linear_combination hmul - t1 - t2 - t3 + t4 + t5
        simp [hR]
  have hXQR : X * Q * R = 0 := Polynomial.funext (fun z => by simpa using hzero z)
  have hXQ : X * Q ≠ 0 := mul_ne_zero X_ne_zero hQ
  have hR0 : R = 0 := (mul_eq_zero.mp hXQR).resolve_left hXQ
  exact sub_eq_zero.mp hR0

/-- Reduce `(P, Q)` to a coprime pair preserving the polynomial L3 identity. -/
private lemma reduce_coprime_l3 {k a : ℂ} {P Q : Polynomial ℂ} (hQ : Q ≠ 0)
    (heq : X ^ 5 * l3PolyNum P Q = Q ^ 2 * (X * kovacicNum k a * P + kovacicDerivNum2 k a * Q)) :
    ∃ P₁ Q₁ : Polynomial ℂ, Q₁ ≠ 0 ∧ IsCoprime P₁ Q₁ ∧
      X ^ 5 * l3PolyNum P₁ Q₁ = Q₁ ^ 2 * (X * kovacicNum k a * P₁ + kovacicDerivNum2 k a * Q₁) := by
  obtain ⟨d, P₁, Q₁, hd, hQ₁_ne, hP₁, hQ₁, hcop⟩ := exists_coprime_div_gcd P Q hQ
  have heq₁ : X ^ 5 * l3PolyNum P₁ Q₁ =
      Q₁ ^ 2 * (X * kovacicNum k a * P₁ + kovacicDerivNum2 k a * Q₁) := by
    have hfac : d ^ 3 * (X ^ 5 * l3PolyNum P₁ Q₁) =
        d ^ 3 * (Q₁ ^ 2 * (X * kovacicNum k a * P₁ + kovacicDerivNum2 k a * Q₁)) := by
      rw [hP₁, hQ₁, l3PolyNum_mul_left] at heq
      linear_combination heq
    exact mul_left_cancel₀ (pow_ne_zero 3 hd) hfac
  exact ⟨P₁, Q₁, hQ₁_ne, hcop, heq₁⟩

/-- Partition the roots of a nonzero polynomial over `ℂ` according to a predicate `A`. -/
private lemma split_roots_by_pred :
    ∀ (n : ℕ) (f : Polynomial ℂ) (A : ℂ → Prop), f.natDegree = n → f ≠ 0 →
      ∃ Q₁ Q₂ : Polynomial ℂ, f = Q₁ * Q₂ ∧
        (∀ c : ℂ, Q₁.eval c = 0 → A c) ∧
        (∀ c : ℂ, Q₂.eval c = 0 → ¬ A c) := by
  intro n
  induction n with
  | zero =>
    intro f A hdeg hf
    refine ⟨f, 1, by simp, ?_, ?_⟩
    · intro c hc
      rw [eq_C_of_natDegree_eq_zero hdeg] at hf hc
      simp at hc
      exact absurd (by simp [hc]) hf
    · intro c hc
      simp at hc
  | succ n ih =>
    intro f A hdeg hf
    have hdeg_pos : f.degree ≠ 0 := by
      rw [degree_eq_natDegree hf, hdeg]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root f hdeg_pos
    rcases dvd_iff_isRoot.mpr hc with ⟨f₁, hf₁⟩
    have hf₁_ne : f₁ ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hf₁; exact hf hf₁
    have hdeg₁ : f₁.natDegree = n := by
      have hXc : (X - C c : Polynomial ℂ).natDegree = 1 := natDegree_X_sub_C c
      have h1 : f.natDegree = 1 + f₁.natDegree := by
        rw [hf₁, natDegree_mul (X_sub_C_ne_zero c) hf₁_ne, hXc]
      omega
    obtain ⟨Q₁, Q₂, hfac, hQ₁, hQ₂⟩ := ih f₁ A hdeg₁ hf₁_ne
    by_cases hAc : A c
    · refine ⟨(X - C c) * Q₁, Q₂, by rw [hf₁, hfac, mul_assoc], ?_, hQ₂⟩
      intro d hd
      simp only [eval_mul, eval_sub, eval_X, eval_C] at hd
      rcases mul_eq_zero.mp hd with hd1 | hd2
      · have hdc : d = c := sub_eq_zero.mp hd1
        rw [hdc]; exact hAc
      · exact hQ₁ d hd2
    · refine ⟨Q₁, (X - C c) * Q₂, by rw [hf₁, hfac]; ring, hQ₁, ?_⟩
      intro d hd
      simp only [eval_mul, eval_sub, eval_X, eval_C] at hd
      rcases mul_eq_zero.mp hd with hd1 | hd2
      · have hdc : d = c := sub_eq_zero.mp hd1
        rw [hdc]; exact hAc
      · exact hQ₂ d hd2

/-- Helper: `coeffPrev p m` is `p.coeff (m - 1)` for `m ≥ 1` and `0` for `m = 0`. -/
private noncomputable def coeffPrev (p : Polynomial ℂ) (m : ℕ) : ℂ :=
  if m = 0 then 0 else p.coeff (m - 1)

/-- Helper: `(p * q).coeff (m + n - 1)` when `deg p ≤ m`, `deg q ≤ n`, `1 ≤ m + n`. -/
private lemma coeff_mul_sub_one_of_natDegree_le {p q : Polynomial ℂ} {m n : ℕ}
    (hmn : 1 ≤ m + n) (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n - 1) = coeffPrev p m * q.coeff n + p.coeff m * coeffPrev q n := by
  rw [coeff_mul]
  by_cases hm : m = 0
  · subst hm
    have hn : 1 ≤ n := by omega
    simp only [zero_add, coeffPrev, ↓reduceIte, zero_mul, Nat.ne_of_gt hn]
    rw [Finset.sum_eq_single (0, n - 1)]
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      rcases x with ⟨a, b⟩
      simp only at hx hne
      have ha : 0 < a := by
        by_contra h0
        apply hne
        ext <;> dsimp <;> omega
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp ha), zero_mul]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
  · by_cases hn : n = 0
    · subst hn
      have hm1 : 1 ≤ m := by omega
      simp only [add_zero, coeffPrev, ↓reduceIte, mul_zero, Nat.ne_of_gt hm1]
      rw [Finset.sum_eq_single (m - 1, 0)]
      · intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        rcases x with ⟨a, b⟩
        simp only at hx hne
        have hb : 0 < b := by
          by_contra h0
          apply hne
          ext <;> dsimp <;> omega
        rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hb), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
    · have hm1 : 1 ≤ m := by omega
      have hn1 : 1 ≤ n := by omega
      simp only [coeffPrev, hm, hn, ↓reduceIte]
      have hpair_ne : (m - 1, n) ≠ (m, n - 1) := by
        intro h
        have := congr_arg Prod.fst h
        dsimp at this
        omega
      have hmem1 : (m - 1, n) ∈ Finset.antidiagonal (m + n - 1) :=
        Finset.mem_antidiagonal.mpr (by omega)
      have hmem2 : (m, n - 1) ∈ Finset.antidiagonal (m + n - 1) :=
        Finset.mem_antidiagonal.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hmem1]
      rw [Finset.sum_eq_single (m, n - 1)]
      · intro x hx hne
        rw [Finset.mem_erase, Finset.mem_antidiagonal] at hx
        rcases x with ⟨a, b⟩
        simp only at hx hne
        by_cases h1 : m < a
        · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
        · have h2 : n < b := by
            by_contra hle
            have : (a = m - 1 ∧ b = n) ∨ (a = m ∧ b = n - 1) := by omega
            rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hx.1 rfl
            · exact hne rfl
          rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_erase.mpr ⟨hpair_ne.symm, hmem2⟩) hnot

/-- Helper: `natDegree (2 * p) ≤ p.natDegree`. -/
private lemma natDegree_two_mul_le (p : Polynomial ℂ) : (2 * p).natDegree ≤ p.natDegree :=
  le_trans natDegree_mul_le (by simp)

/-- Helper: `natDegree (3 * p) ≤ p.natDegree`. -/
private lemma natDegree_three_mul_le (p : Polynomial ℂ) : (3 * p).natDegree ≤ p.natDegree :=
  le_trans natDegree_mul_le (by simp)

/-- Local analysis at `z = ∞`: `P.natDegree ≤ Q.natDegree` and `(A_∞, B_∞) ∈ {(0, 0), (a, -1), (-a, 1)}`. -/
private lemma analyze_infinity {k a : ℂ} {P Q : Polynomial ℂ}
    (ha_ne : a ≠ 0) (hQ_ne : Q ≠ 0) (hq_pos : 1 ≤ Q.natDegree)
    (heq : X ^ 5 * l3PolyNum P Q = Q ^ 2 * (X * kovacicNum k a * P + kovacicDerivNum2 k a * Q)) :
    P.natDegree ≤ Q.natDegree ∧
      let q := Q.natDegree
      let qL := Q.coeff q
      let qL1 := Q.coeff (q - 1)
      let pL := P.coeff q
      let pL1 := P.coeff (q - 1)
      let Ainf := pL / qL
      let Binf := (pL1 - Ainf * qL1) / qL
      (Ainf = 0 ∧ Binf = 0) ∨ (Ainf = a ∧ Binf = -1) ∨ (Ainf = -a ∧ Binf = 1) := by
  set q := Q.natDegree
  have hNr_deg : (kovacicNum k a).natDegree ≤ 4 := by unfold kovacicNum; compute_degree!
  have hMr_deg : (kovacicDerivNum2 k a).natDegree ≤ 3 := by unfold kovacicDerivNum2; compute_degree!
  have hP_deg : P.natDegree ≤ q := by
    by_contra! hgt
    have hP_ne : P ≠ 0 := by intro h0; rw [h0] at hgt; simp at hgt
    set p := P.natDegree
    have hP3_deg : (X ^ 5 * P ^ 3).natDegree = 5 + 3 * p := by
      rw [natDegree_mul (pow_ne_zero 5 X_ne_zero) (pow_ne_zero 3 hP_ne), natDegree_X_pow,
        natDegree_pow]
    have hQ'_deg : (derivative Q).natDegree ≤ q :=
      le_trans (natDegree_derivative_le Q) (Nat.sub_le _ _)
    have hQ''_deg : (derivative (derivative Q)).natDegree ≤ q :=
      le_trans (natDegree_derivative_le _) (le_trans (Nat.sub_le _ _) hQ'_deg)
    have hP'_deg : (derivative P).natDegree ≤ p - 1 := natDegree_derivative_le P
    have hP''_deg : (derivative (derivative P)).natDegree ≤ p - 1 :=
      le_trans (natDegree_derivative_le _) (le_trans (Nat.sub_le _ _) hP'_deg)
    have hrest_deg : (X ^ 5 * (derivative (derivative P) * Q ^ 2 - 2 * derivative P * derivative Q * Q -
        P * derivative (derivative Q) * Q + 2 * P * (derivative Q) ^ 2 +
        3 * P * derivative P * Q - 3 * P ^ 2 * derivative Q)).natDegree < 5 + 3 * p := by
      have ht1 : (derivative (derivative P) * Q ^ 2).natDegree < 3 * p := by
        have := natDegree_mul_le_of_le hP''_deg (natDegree_pow_le_of_le 2 (le_refl q)); omega
      have ht2 : (2 * derivative P * derivative Q * Q).natDegree < 3 * p := by
        have h2a : (2 * derivative P).natDegree ≤ p - 1 :=
          le_trans (natDegree_two_mul_le _) hP'_deg
        have := natDegree_mul_le_of_le (natDegree_mul_le_of_le h2a hQ'_deg) (le_refl q); omega
      have ht3 : (P * derivative (derivative Q) * Q).natDegree < 3 * p := by
        have := natDegree_mul_le_of_le (natDegree_mul_le_of_le (le_refl p) hQ''_deg) (le_refl q); omega
      have ht4 : (2 * P * (derivative Q) ^ 2).natDegree < 3 * p := by
        have h4a : (2 * P).natDegree ≤ p := natDegree_two_mul_le P
        have := natDegree_mul_le_of_le h4a (natDegree_pow_le_of_le 2 hQ'_deg); omega
      have ht5 : (3 * P * derivative P * Q).natDegree < 3 * p := by
        have h5a : (3 * P).natDegree ≤ p := natDegree_three_mul_le P
        have := natDegree_mul_le_of_le (natDegree_mul_le_of_le h5a hP'_deg) (le_refl q); omega
      have ht6 : (3 * P ^ 2 * derivative Q).natDegree < 3 * p := by
        have h6a : (3 * P ^ 2).natDegree ≤ 2 * p :=
          le_trans (natDegree_three_mul_le _) (natDegree_pow_le_of_le 2 (le_refl p))
        have := natDegree_mul_le_of_le h6a hQ'_deg; omega
      have hinner : (derivative (derivative P) * Q ^ 2 - 2 * derivative P * derivative Q * Q -
          P * derivative (derivative Q) * Q + 2 * P * (derivative Q) ^ 2 +
          3 * P * derivative P * Q - 3 * P ^ 2 * derivative Q).natDegree < 3 * p := by
        refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ht6)
        refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ht5)
        refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ht4)
        refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ht3)
        exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ht1 ht2)
      calc (X ^ 5 * _).natDegree
          ≤ (X ^ 5 : Polynomial ℂ).natDegree + _ := natDegree_mul_le
        _ < 5 + 3 * p := by rw [natDegree_X_pow]; omega
    have hLHS_eq : X ^ 5 * l3PolyNum P Q = X ^ 5 * P ^ 3 +
        X ^ 5 * (derivative (derivative P) * Q ^ 2 - 2 * derivative P * derivative Q * Q -
          P * derivative (derivative Q) * Q + 2 * P * (derivative Q) ^ 2 +
          3 * P * derivative P * Q - 3 * P ^ 2 * derivative Q) := by
      unfold l3PolyNum; ring
    have hLHS_deg : (X ^ 5 * l3PolyNum P Q).natDegree = 5 + 3 * p := by
      rw [hLHS_eq, natDegree_add_eq_left_of_natDegree_lt (by rw [hP3_deg]; exact hrest_deg), hP3_deg]
    have hRHS_deg : (Q ^ 2 * (X * kovacicNum k a * P + kovacicDerivNum2 k a * Q)).natDegree <
        5 + 3 * p := by
      have hr1 : (X * kovacicNum k a * P).natDegree ≤ 5 + p := by
        have h1 := natDegree_mul_le_of_le (natDegree_X (R := ℂ)).le hNr_deg
        have h2 := natDegree_mul_le_of_le h1 (le_refl p)
        omega
      have hr2 : (kovacicDerivNum2 k a * Q).natDegree ≤ 3 + q :=
        natDegree_mul_le_of_le hMr_deg (le_refl q)
      have hr3 : (X * kovacicNum k a * P + kovacicDerivNum2 k a * Q).natDegree ≤ 5 + p :=
        le_trans (natDegree_add_le _ _) (max_le hr1 (by omega))
      have hr4 := natDegree_mul_le_of_le (natDegree_pow_le_of_le 2 (le_refl q)) hr3
      omega
    rw [heq] at hLHS_deg
    omega
  refine ⟨hP_deg, ?_⟩
  set qL : ℂ := Q.coeff q
  set qL1 : ℂ := Q.coeff (q - 1)
  set pL : ℂ := P.coeff q
  set pL1 : ℂ := P.coeff (q - 1)
  have hqL_ne : qL ≠ 0 := leadingCoeff_ne_zero.mpr hQ_ne
  set Ainf : ℂ := pL / qL
  set Binf : ℂ := (pL1 - Ainf * qL1) / qL
  have hpL_eq : pL = Ainf * qL := by simp [Ainf, div_mul_cancel₀ _ hqL_ne]
  have hpL1_eq : pL1 = Ainf * qL1 + Binf * qL := by
    simp [Binf, div_mul_cancel₀ _ hqL_ne]
  have hP'_deg : (derivative P).natDegree ≤ q - 1 :=
    le_trans (natDegree_derivative_le P) (Nat.sub_le_sub_right hP_deg 1)
  have hQ'_deg : (derivative Q).natDegree ≤ q - 1 := natDegree_derivative_le Q
  have hlow_coeff : ∀ j : ℕ, 3 * q - 1 ≤ j →
      (derivative (derivative P) * Q ^ 2 - 2 * derivative P * derivative Q * Q -
        P * derivative (derivative Q) * Q + 2 * P * (derivative Q) ^ 2).coeff j = 0 := by
    intro j hj
    have hP''2 : (derivative (derivative P)).natDegree ≤ q - 2 := by
      have := natDegree_derivative_le (derivative P)
      omega
    have hQ''2 : (derivative (derivative Q)).natDegree ≤ q - 2 := by
      have := natDegree_derivative_le (derivative Q)
      omega
    have ht1 : (derivative (derivative P) * Q ^ 2).natDegree < j := by
      by_cases hq1 : q = 1
      · have hP''0 : derivative (derivative P) = 0 := by
          rw [eq_C_of_natDegree_eq_zero (by omega : (derivative P).natDegree = 0), derivative_C]
        rw [hP''0, zero_mul, natDegree_zero]; omega
      · have := natDegree_mul_le_of_le hP''2 (natDegree_pow_le_of_le 2 (le_refl q)); omega
    have ht2 : (2 * derivative P * derivative Q * Q).natDegree < j := by
      have h2a : (2 * derivative P).natDegree ≤ q - 1 :=
        le_trans (natDegree_two_mul_le _) hP'_deg
      have := natDegree_mul_le_of_le (natDegree_mul_le_of_le h2a hQ'_deg) (le_refl q)
      omega
    have ht3 : (P * derivative (derivative Q) * Q).natDegree < j := by
      by_cases hq1 : q = 1
      · have hQ''0 : derivative (derivative Q) = 0 := by
          rw [eq_C_of_natDegree_eq_zero (by omega : (derivative Q).natDegree = 0), derivative_C]
        rw [hQ''0, mul_zero, zero_mul, natDegree_zero]; omega
      · have := natDegree_mul_le_of_le (natDegree_mul_le_of_le hP_deg hQ''2) (le_refl q); omega
    have ht4 : (2 * P * (derivative Q) ^ 2).natDegree < j := by
      have h4a : (2 * P).natDegree ≤ q := le_trans (natDegree_two_mul_le P) hP_deg
      have := natDegree_mul_le_of_le h4a (natDegree_pow_le_of_le 2 hQ'_deg)
      omega
    have hdeg : (derivative (derivative P) * Q ^ 2 - 2 * derivative P * derivative Q * Q -
        P * derivative (derivative Q) * Q + 2 * P * (derivative Q) ^ 2).natDegree < j := by
      refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ht4)
      refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ht3)
      exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ht1 ht2)
    exact coeff_eq_zero_of_natDegree_lt hdeg
  -- (1) coeff (5 + 3*q) of heq gives Ainf^3 = a^2 * Ainf.
  have hAinf_eq : Ainf ^ 3 = a ^ 2 * Ainf := by
    have htop := congr_arg (fun p => p.coeff (3 * q + 5)) heq
    dsimp only at htop
    rw [coeff_X_pow_mul] at htop
    have hlhs : (l3PolyNum P Q).coeff (3 * q) = pL ^ 3 := by
      have hsplit : l3PolyNum P Q =
          (derivative (derivative P) * Q ^ 2 - 2 * derivative P * derivative Q * Q -
            P * derivative (derivative Q) * Q + 2 * P * (derivative Q) ^ 2) +
          (3 * P * derivative P * Q - 3 * P ^ 2 * derivative Q) + P ^ 3 := by
        unfold l3PolyNum; ring
      rw [hsplit, coeff_add, coeff_add, hlow_coeff (3 * q) (by omega), zero_add]
      have hmid : (3 * P * derivative P * Q - 3 * P ^ 2 * derivative Q).coeff (3 * q) = 0 := by
        have hm1 : (3 * P * derivative P * Q).natDegree < 3 * q := by
          have h3P : (3 * P).natDegree ≤ q := le_trans (natDegree_three_mul_le P) hP_deg
          have := natDegree_mul_le_of_le (natDegree_mul_le_of_le h3P hP'_deg) (le_refl q); omega
        have hm2 : (3 * P ^ 2 * derivative Q).natDegree < 3 * q := by
          have h3P2 : (3 * P ^ 2).natDegree ≤ 2 * q :=
            le_trans (natDegree_three_mul_le _) (natDegree_pow_le_of_le 2 hP_deg)
          have := natDegree_mul_le_of_le h3P2 hQ'_deg; omega
        exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hm1 hm2))
      rw [hmid, zero_add]
      rw [pow_three, show 3 * q = q + (q + q) by omega,
        Polynomial.coeff_mul_of_natDegree_le hP_deg (natDegree_mul_le_of_le hP_deg hP_deg),
        Polynomial.coeff_mul_of_natDegree_le hP_deg hP_deg]
      ring
    have hrhs : (Q ^ 2 * (X * kovacicNum k a * P + kovacicDerivNum2 k a * Q)).coeff (3 * q + 5) =
        a ^ 2 * pL * qL ^ 2 := by
      rw [mul_add, coeff_add]
      have hpart2 : (Q ^ 2 * (kovacicDerivNum2 k a * Q)).coeff (3 * q + 5) = 0 := by
        have := natDegree_mul_le_of_le (natDegree_pow_le_of_le 2 (le_refl q))
          (natDegree_mul_le_of_le hMr_deg (le_refl q))
        exact coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hpart2, add_zero]
      have hre : Q ^ 2 * (X * kovacicNum k a * P) = X * (kovacicNum k a * (P * Q ^ 2)) := by ring
      rw [hre, show 3 * q + 5 = (3 * q + 4) + 1 by omega, coeff_X_mul]
      rw [show 3 * q + 4 = 4 + (q + 2 * q) by omega,
        Polynomial.coeff_mul_of_natDegree_le hNr_deg
          (natDegree_mul_le_of_le hP_deg (natDegree_pow_le_of_le 2 (le_refl q)))]
      rw [Polynomial.coeff_mul_of_natDegree_le hP_deg (natDegree_pow_le_of_le 2 (le_refl q))]
      have hQ2 : (Q ^ 2).coeff (2 * q) = qL ^ 2 := by
        rw [pow_two, two_mul, Polynomial.coeff_mul_of_natDegree_le (le_refl q) (le_refl q)]; ring
      have hNr4 : (kovacicNum k a).coeff 4 = a ^ 2 := by
        unfold kovacicNum; compute_degree!
      rw [hQ2, hNr4]; ring
    rw [hlhs, hrhs, hpL_eq] at htop
    have hfac : qL ^ 3 * (Ainf ^ 3 - a ^ 2 * Ainf) = 0 := by linear_combination htop
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 3 hqL_ne))
  -- (2) coeff (4 + 3*q) of heq gives (3 * Ainf^2 - a^2) * Binf = -2 * a * Ainf.
  have hBinf_eq : (3 * Ainf ^ 2 - a ^ 2) * Binf = -2 * a * Ainf := by
    have hsub := congr_arg (fun p => p.coeff ((3 * q - 1) + 5)) heq
    dsimp only at hsub
    rw [coeff_X_pow_mul] at hsub
    have hlhs : (l3PolyNum P Q).coeff (3 * q - 1) = 3 * pL ^ 2 * pL1 := by
      have hsplit : l3PolyNum P Q =
          (derivative (derivative P) * Q ^ 2 - 2 * derivative P * derivative Q * Q -
            P * derivative (derivative Q) * Q + 2 * P * (derivative Q) ^ 2) +
          (3 * P * derivative P * Q - 3 * P ^ 2 * derivative Q) + P ^ 3 := by
        unfold l3PolyNum; ring
      rw [hsplit, coeff_add, coeff_add, hlow_coeff (3 * q - 1) (le_refl _), zero_add]
      have hmid : (3 * P * derivative P * Q - 3 * P ^ 2 * derivative Q).coeff (3 * q - 1) = 0 := by
        rw [coeff_sub]
        have hm1 : (3 * P * derivative P * Q).coeff (3 * q - 1) = 3 * pL * ((q : ℂ) * pL) * qL := by
          have hre : 3 * P * derivative P * Q = C (3 : ℂ) * ((P * derivative P) * Q) := by
            simp [map_ofNat]; ring
          rw [hre, coeff_C_mul]
          rw [show 3 * q - 1 = (q + (q - 1)) + q by omega,
            Polynomial.coeff_mul_of_natDegree_le (natDegree_mul_le_of_le hP_deg hP'_deg) (le_refl q),
            Polynomial.coeff_mul_of_natDegree_le hP_deg hP'_deg, coeff_derivative,
            show q - 1 + 1 = q by omega]
          have hq_cast : ((q - 1 : ℕ) : ℂ) + 1 = (q : ℂ) := by norm_cast; omega
          rw [hq_cast]; ring
        have hm2 : (3 * P ^ 2 * derivative Q).coeff (3 * q - 1) = 3 * pL ^ 2 * ((q : ℂ) * qL) := by
          have hre : 3 * P ^ 2 * derivative Q = C (3 : ℂ) * (P ^ 2 * derivative Q) := by
            simp [map_ofNat]; ring
          rw [hre, coeff_C_mul]
          rw [show 3 * q - 1 = 2 * q + (q - 1) by omega,
            Polynomial.coeff_mul_of_natDegree_le (natDegree_pow_le_of_le 2 hP_deg) hQ'_deg,
            coeff_derivative, show q - 1 + 1 = q by omega]
          have hP2 : (P ^ 2).coeff (2 * q) = pL ^ 2 := by
            rw [pow_two, two_mul, Polynomial.coeff_mul_of_natDegree_le hP_deg hP_deg]; ring
          have hq_cast : ((q - 1 : ℕ) : ℂ) + 1 = (q : ℂ) := by norm_cast; omega
          rw [hP2, hq_cast]; ring
        rw [hm1, hm2]; ring
      rw [hmid, zero_add]
      rw [pow_three, show 3 * q - 1 = q + 2 * q - 1 by omega]
      rw [coeff_mul_sub_one_of_natDegree_le (by omega) hP_deg
        (by simpa [two_mul] using natDegree_mul_le_of_le hP_deg hP_deg)]
      have hP2_top : (P * P).coeff (2 * q) = pL ^ 2 := by
        rw [two_mul, Polynomial.coeff_mul_of_natDegree_le hP_deg hP_deg]; ring
      have hP2_sub : (P * P).coeff (2 * q - 1) = 2 * pL * pL1 := by
        rw [show 2 * q - 1 = q + q - 1 by omega,
          coeff_mul_sub_one_of_natDegree_le (by omega) hP_deg hP_deg]
        simp only [coeffPrev, show q ≠ 0 by omega, ↓reduceIte]
        ring
      simp only [coeffPrev, show q ≠ 0 by omega, show 2 * q ≠ 0 by omega, ↓reduceIte,
        hP2_top, hP2_sub]
      ring
    have hrhs : (Q ^ 2 * (X * kovacicNum k a * P + kovacicDerivNum2 k a * Q)).coeff
        ((3 * q - 1) + 5) =
        -2 * a * pL * qL ^ 2 + a ^ 2 * pL1 * qL ^ 2 + 2 * a ^ 2 * pL * qL * qL1 := by
      rw [mul_add, coeff_add]
      have hpart2 : (Q ^ 2 * (kovacicDerivNum2 k a * Q)).coeff ((3 * q - 1) + 5) = 0 := by
        have := natDegree_mul_le_of_le (natDegree_pow_le_of_le 2 (le_refl q))
          (natDegree_mul_le_of_le hMr_deg (le_refl q))
        exact coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hpart2, add_zero]
      have hre : Q ^ 2 * (X * kovacicNum k a * P) = X * (kovacicNum k a * (P * Q ^ 2)) := by ring
      rw [hre, show (3 * q - 1) + 5 = (4 + (q + 2 * q) - 1) + 1 by omega, coeff_X_mul]
      rw [coeff_mul_sub_one_of_natDegree_le (by omega) hNr_deg
        (natDegree_mul_le_of_le hP_deg (natDegree_pow_le_of_le 2 (le_refl q)))]
      have hNr4 : (kovacicNum k a).coeff 4 = a ^ 2 := by
        unfold kovacicNum; compute_degree!
      have hNr3 : (kovacicNum k a).coeff 3 = -2 * a := by
        unfold kovacicNum; simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
        norm_num
      have hPQ2_top : (P * Q ^ 2).coeff (q + 2 * q) = pL * qL ^ 2 := by
        rw [Polynomial.coeff_mul_of_natDegree_le hP_deg (natDegree_pow_le_of_le 2 (le_refl q)),
          pow_two, two_mul, Polynomial.coeff_mul_of_natDegree_le (le_refl q) (le_refl q)]
        ring
      have hPQ2_sub : (P * Q ^ 2).coeff (q + 2 * q - 1) = pL1 * qL ^ 2 + 2 * pL * qL * qL1 := by
        rw [coeff_mul_sub_one_of_natDegree_le (by omega) hP_deg (natDegree_pow_le_of_le 2 (le_refl q))]
        have hQ2_top : (Q ^ 2).coeff (2 * q) = qL ^ 2 := by
          rw [pow_two, two_mul, Polynomial.coeff_mul_of_natDegree_le (le_refl q) (le_refl q)]; ring
        have hQ2_sub : (Q ^ 2).coeff (2 * q - 1) = 2 * qL * qL1 := by
          rw [pow_two, show 2 * q - 1 = q + q - 1 by omega,
            coeff_mul_sub_one_of_natDegree_le (by omega) (le_refl q) (le_refl q)]
          simp only [coeffPrev, show q ≠ 0 by omega, ↓reduceIte]
          ring
        simp only [coeffPrev, show q ≠ 0 by omega, show 2 * q ≠ 0 by omega, ↓reduceIte,
          hQ2_top, hQ2_sub]
        ring
      simp only [coeffPrev, show (4 : ℕ) ≠ 0 by norm_num, show q + 2 * q ≠ 0 by omega, ↓reduceIte,
        Nat.reduceSub, hNr4, hNr3, hPQ2_top, hPQ2_sub]
      ring
    rw [hlhs, hrhs, hpL_eq, hpL1_eq] at hsub
    have hfac : qL ^ 3 * ((3 * Ainf ^ 2 - a ^ 2) * Binf + 2 * a * Ainf) = 0 := by
      linear_combination hsub - 3 * qL ^ 2 * qL1 * hAinf_eq
    have h0 := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 3 hqL_ne)
    linear_combination h0
  -- (3) Solve for (Ainf, Binf).
  have hfac : Ainf * (Ainf - a) * (Ainf + a) = 0 := by linear_combination hAinf_eq
  rcases mul_eq_zero.mp hfac with h1 | h3
  · rcases mul_eq_zero.mp h1 with h0 | h2
    · left
      refine ⟨h0, ?_⟩
      rw [h0] at hBinf_eq
      have h : -a ^ 2 * Binf = 0 := by linear_combination hBinf_eq
      exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 ha_ne))
    · right; left
      have hA : Ainf = a := sub_eq_zero.mp h2
      refine ⟨hA, ?_⟩
      rw [hA] at hBinf_eq
      have h : 2 * a ^ 2 * (Binf + 1) = 0 := by linear_combination hBinf_eq
      have h' := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha_ne))
      linear_combination h'
  · right; right
    have hA : Ainf = -a := by linear_combination h3
    refine ⟨hA, ?_⟩
    rw [hA] at hBinf_eq
    have h : 2 * a ^ 2 * (Binf - 1) = 0 := by linear_combination hBinf_eq
    have h' := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha_ne))
    exact sub_eq_zero.mp h'

/-- Complete proof of Theorem 1, Kovacic Case 2: no rational solution `θ = P / Q ∈ ℂ(z)`
    exists for `kovacicL3LogDeriv (kovacicPotential (κ₀ : ℂ) (α : ℂ)) θ = 0` whenever
    `κ₀ > 0` and `α ≠ 0`. -/
theorem theorem1_case2_full (κ₀ α : ℝ) (hκ : 0 < κ₀) (hα : α ≠ 0) :
    ¬ ∃ (P Q : Polynomial ℂ), Q ≠ 0 ∧
      ∀ z : ℂ, z ≠ 0 → Q.eval z ≠ 0 →
        kovacicL3LogDeriv (kovacicPotential (κ₀ : ℂ) (α : ℂ))
          (fun w => P.eval w / Q.eval w) z = 0 := by
  rintro ⟨P_raw, Q_raw, hQ_raw, hl3⟩
  set k : ℂ := (κ₀ : ℂ)
  set a : ℂ := (α : ℂ)
  have hk_ne : k ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hκ)
  have ha_ne : a ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  -- Step 1 & 2: Clear denominators and reduce to coprime (P, Q).
  have heq_raw := l3_poly_eq hQ_raw hl3
  obtain ⟨P, Q, hQ_ne, hcop, heq⟩ := reduce_coprime_l3 hQ_raw heq_raw
  -- Step 3: Factor Q = X ^ m * Q₀ with Q₀.eval 0 ≠ 0.
  obtain ⟨m, Q₀, hQ_fac, hQ₀_0⟩ := factor_out_X Q hQ_ne
  have hQ₀_ne : Q₀ ≠ 0 := by
    intro h0; rw [h0] at hQ₀_0; simp at hQ₀_0
  have hQ₀_root_ne0 : ∀ c : ℂ, Q₀.eval c = 0 → c ≠ 0 := by
    intro c hc h0; subst h0; exact hQ₀_0 hc
  have hP_ne0_at_Q₀_root : ∀ c : ℂ, Q₀.eval c = 0 → P.eval c ≠ 0 := by
    intro c hc hPc
    rcases hcop with ⟨u, v, huv⟩
    have h1 := congr_arg (eval c) huv
    have hQc : Q.eval c = 0 := by rw [hQ_fac]; simp [hc]
    simp [hPc, hQc] at h1
  -- Step 4: Every root c of Q₀ is simple and satisfies P(c) = Q'(c) or P(c) = 2 * Q'(c).
  have hQ₀_res : ∀ c : ℂ, Q₀.eval c = 0 →
      (P.eval c - (derivative Q).eval c) * (P.eval c - 2 * (derivative Q).eval c) = 0 := by
    intro c hc
    have hc_ne : c ≠ 0 := hQ₀_root_ne0 c hc
    have hPc_ne : P.eval c ≠ 0 := hP_ne0_at_Q₀_root c hc
    have hQc : Q.eval c = 0 := by rw [hQ_fac]; simp [hc]
    have heval := congr_arg (eval c) heq
    unfold l3PolyNum at heval
    simp only [eval_mul, eval_pow, eval_ofNat, eval_X, eval_add, eval_sub,
      hQc, mul_zero, sub_zero, zero_add, add_zero, zero_sub, zero_pow (by norm_num : 2 ≠ 0),
      zero_mul] at heval
    have hc5 : c ^ 5 ≠ 0 := pow_ne_zero 5 hc_ne
    have h1 : 2 * P.eval c * (derivative Q).eval c ^ 2 -
        3 * P.eval c ^ 2 * (derivative Q).eval c + P.eval c ^ 3 = 0 :=
      (mul_eq_zero.mp heval).resolve_left hc5
    have h2 : P.eval c * ((P.eval c - (derivative Q).eval c) *
        (P.eval c - 2 * (derivative Q).eval c)) = 0 := by
      linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left hPc_ne
  have hQ₀_simple : ∀ c : ℂ, Q₀.eval c = 0 → (derivative Q₀).eval c ≠ 0 := by
    intro c hc hQ₀'c
    have hQ'c : (derivative Q).eval c = 0 := by
      rw [hQ_fac, derivative_mul]
      simp [hc, hQ₀'c]
    have hres := hQ₀_res c hc
    rw [hQ'c] at hres
    have hPc0 : P.eval c = 0 := by
      have : (P.eval c) ^ 2 = 0 := by linear_combination hres
      exact pow_eq_zero this
    exact hP_ne0_at_Q₀_root c hc hPc0
  -- Split Q₀ = Q₁ * Q₂ into residue-1 roots and residue-2 roots.
  obtain ⟨Q₁, Q₂, hQ₀_split, hQ₁_roots, hQ₂_roots⟩ :=
    split_roots_by_pred Q₀.natDegree Q₀ (fun c => P.eval c = (derivative Q).eval c) rfl hQ₀_ne
  have hQ₁_ne : Q₁ ≠ 0 := by intro h0; rw [h0, zero_mul] at hQ₀_split; exact hQ₀_ne hQ₀_split
  have hQ₂_ne : Q₂ ≠ 0 := by intro h0; rw [h0, mul_zero] at hQ₀_split; exact hQ₀_ne hQ₀_split
  set R_Q : Polynomial ℂ := derivative Q₁ * Q₂ + 2 * Q₁ * derivative Q₂
  have hQ₀_sub : ∀ c : ℂ, Q₀.eval c = 0 → (P - X ^ m * R_Q).eval c = 0 := by
    intro c hc
    have hQ'c : (derivative Q).eval c =
        c ^ m * ((derivative Q₁).eval c * Q₂.eval c + Q₁.eval c * (derivative Q₂).eval c) := by
      rw [hQ_fac, derivative_mul]
      simp only [eval_add, eval_mul, eval_pow, eval_X, hc, mul_zero, zero_add]
      rw [hQ₀_split, derivative_mul]
      simp
    have hsplit_c : Q₁.eval c * Q₂.eval c = 0 := by
      rw [← eval_mul, ← hQ₀_split]; exact hc
    rcases mul_eq_zero.mp hsplit_c with h1 | h2
    · have hPc : P.eval c = (derivative Q).eval c := hQ₁_roots c h1
      rw [hQ'c, h1] at hPc
      simp only [R_Q, eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_ofNat, h1,
        zero_mul, mul_zero, add_zero] at hPc ⊢
      linear_combination hPc
    · have hPc_ne1 : P.eval c ≠ (derivative Q).eval c := hQ₂_roots c h2
      have hres := hQ₀_res c hc
      have hPc : P.eval c = 2 * (derivative Q).eval c := by
        rcases mul_eq_zero.mp hres with ha1 | ha2
        · exact absurd (sub_eq_zero.mp ha1) hPc_ne1
        · exact sub_eq_zero.mp ha2
      rw [hQ'c, h2] at hPc
      simp only [R_Q, eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_ofNat, h2,
        mul_zero, zero_add] at hPc ⊢
      linear_combination hPc
  obtain ⟨S, hS_eq⟩ := dvd_of_simple_roots_subset Q₀.natDegree Q₀ (P - X ^ m * R_Q) rfl hQ₀_ne
    hQ₀_simple hQ₀_sub
  have hP_eq : P = S * Q₀ + X ^ m * R_Q := by linear_combination hS_eq
  -- Step 5: Analyze z = 0 to show m ∈ {1, 2} and constrain S.coeff (m - 1).
  have hNr0 : (kovacicNum k a).eval 0 = a ^ 2 := by unfold kovacicNum; simp
  have hMr0 : (kovacicDerivNum2 k a).eval 0 = -2 * a ^ 2 := by unfold kovacicDerivNum2; simp
  have hP0_ne : 1 ≤ m → P.eval 0 ≠ 0 := by
    intro hm1 hP0
    have hQ0 : Q.eval 0 = 0 := by rw [hQ_fac]; simp [zero_pow (by omega : m ≠ 0)]
    rcases hcop with ⟨u, v, huv⟩
    have h1 := congr_arg (eval 0) huv
    simp [hP0, hQ0] at h1
  have hm_ne0 : m ≠ 0 := by
    intro hm0
    subst hm0
    have hQ0 : Q.eval 0 = Q₀.eval 0 := by rw [hQ_fac]; simp
    have h0 := congr_arg (eval 0) heq
    simp only [eval_mul, eval_pow, eval_X, eval_add, hQ0, hMr0,
      zero_pow (by norm_num : 5 ≠ 0), zero_mul, zero_add] at h0
    have hne : (Q₀.eval 0) ^ 2 * (-2 * a ^ 2 * Q₀.eval 0) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hQ₀_0)
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha_ne)) hQ₀_0)
    exact absurd h0.symm hne
  have hm_le2 : m ≤ 2 := by
    by_contra! hgt
    have hm3 : 3 ≤ m := hgt
    have hP0 : P.eval 0 ≠ 0 := hP0_ne (by omega)
    have hQ_pow : Q = X ^ 3 * (X ^ (m - 3) * Q₀) := by
      rw [hQ_fac, ← mul_assoc, ← pow_add]; congr 2; omega
    have hQ'_0 : (derivative Q).eval 0 = 0 := by
      rw [hQ_fac, derivative_mul, derivative_X_pow]
      simp [zero_pow (by omega : m ≠ 0), zero_pow (by omega : m - 1 ≠ 0)]
    have hQ''_0 : (derivative (derivative Q)).eval 0 = 0 := by
      rw [hQ_fac, derivative_mul, derivative_add, derivative_mul, derivative_mul,
        derivative_X_pow, derivative_mul, derivative_C, derivative_X_pow]
      simp [zero_pow (by omega : m ≠ 0), zero_pow (by omega : m - 1 ≠ 0),
        zero_pow (by omega : m - 1 - 1 ≠ 0)]
    have hQ0 : Q.eval 0 = 0 := by rw [hQ_fac]; simp [zero_pow (by omega : m ≠ 0)]
    have hRHS_div : Q ^ 2 * (X * kovacicNum k a * P + kovacicDerivNum2 k a * Q) =
        X ^ 5 * (X * (X ^ (m - 3) * Q₀) ^ 2 * (X * kovacicNum k a * P + kovacicDerivNum2 k a * Q)) := by
      rw [hQ_pow]; ring
    rw [hRHS_div] at heq
    have hcancel := mul_left_cancel₀ (pow_ne_zero 5 X_ne_zero) heq
    have h0 := congr_arg (eval 0) hcancel
    unfold l3PolyNum at h0
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_ofNat, eval_X,
      hQ0, hQ'_0, hQ''_0, mul_zero, zero_mul, sub_zero, zero_add,
      zero_pow (by norm_num : 2 ≠ 0)] at h0
    exact pow_ne_zero 3 hP0 h0
  have hB0_cases : (m = 1 ∧ S.coeff 0 = 2) ∨
      (m = 2 ∧ ((S.coeff 0 = a ∧ S.coeff 1 = 3) ∨ (S.coeff 0 = -a ∧ S.coeff 1 = 1))) := by
    have hm12 : m = 1 ∨ m = 2 := by omega
    rcases hm12 with hm1 | hm2
    · left
      refine ⟨hm1, ?_⟩
      have hQ1 : Q = X * Q₀ := by rw [hQ_fac, hm1, pow_one]
      have hP0_eq : P.eval 0 = S.coeff 0 * Q₀.eval 0 := by
        rw [hP_eq, hm1]; simp [coeff_zero_eq_eval_zero]
      have hcancel : X ^ 3 * (X ^ 2 * l3PolyNum P Q) =
          X ^ 3 * (Q₀ ^ 2 * (kovacicNum k a * P + kovacicDerivNum2 k a * Q₀)) := by
        calc X ^ 3 * (X ^ 2 * l3PolyNum P Q)
            = X ^ 5 * l3PolyNum P Q := by ring
          _ = Q ^ 2 * (X * kovacicNum k a * P + kovacicDerivNum2 k a * Q) := heq
          _ = X ^ 3 * (Q₀ ^ 2 * (kovacicNum k a * P + kovacicDerivNum2 k a * Q₀)) := by
              rw [hQ1]; ring
      have h2 := mul_left_cancel₀ (pow_ne_zero 3 X_ne_zero) hcancel
      have h0 := congr_arg (eval 0) h2
      simp only [eval_mul, eval_pow, eval_X, eval_add, hNr0, hMr0, hP0_eq,
        zero_pow (by norm_num : 2 ≠ 0), zero_mul] at h0
      have hfac : (a ^ 2 * (Q₀.eval 0) ^ 3) * (S.coeff 0 - 2) = 0 := by linear_combination -h0
      have hne : a ^ 2 * (Q₀.eval 0) ^ 3 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 ha_ne) (pow_ne_zero 3 hQ₀_0)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)
    · right
      refine ⟨hm2, ?_⟩
      have hQ2 : Q = X ^ 2 * Q₀ := by rw [hQ_fac, hm2]
      have hcancel : X ^ 5 * l3PolyNum P Q =
          X ^ 5 * (Q₀ ^ 2 * (kovacicNum k a * P + X * kovacicDerivNum2 k a * Q₀)) := by
        calc X ^ 5 * l3PolyNum P Q
            = Q ^ 2 * (X * kovacicNum k a * P + kovacicDerivNum2 k a * Q) := heq
          _ = X ^ 5 * (Q₀ ^ 2 * (kovacicNum k a * P + X * kovacicDerivNum2 k a * Q₀)) := by
              rw [hQ2]; ring
      have h2 := mul_left_cancel₀ (pow_ne_zero 5 X_ne_zero) hcancel
      have hQ0 : Q.coeff 0 = 0 := by rw [hQ2]; simp [coeff_zero_eq_eval_zero]
      have hQ1 : Q.coeff 1 = 0 := by rw [hQ2, coeff_X_pow_mul']; norm_num
      have hQ'0 : (derivative Q).coeff 0 = 0 := by
        rw [coeff_derivative, zero_add]; simp [hQ1]
      have hQ'1 : (derivative Q).coeff 1 = 2 * Q₀.coeff 0 := by
        have hQ'_eq : derivative Q = C (2 : ℂ) * (X * Q₀) + X ^ 2 * derivative Q₀ := by
          rw [hQ2, derivative_mul, derivative_X_pow]
          simp only [Nat.cast_ofNat, Nat.add_sub_cancel, pow_one, map_ofNat]
          ring
        rw [hQ'_eq, coeff_add, coeff_C_mul, coeff_X_mul, coeff_X_pow_mul']
        norm_num
      have hP0 : P.coeff 0 = S.coeff 0 * Q₀.coeff 0 := by
        rw [hP_eq, hm2, coeff_add, Polynomial.mul_coeff_zero, coeff_X_pow_mul']
        simp
      have hP1 : P.coeff 1 = S.coeff 0 * Q₀.coeff 1 + S.coeff 1 * Q₀.coeff 0 := by
        rw [hP_eq, hm2, coeff_add, Polynomial.mul_coeff_one, coeff_X_pow_mul']
        simp
      have hq0_ne : Q₀.coeff 0 ≠ 0 := by rwa [coeff_zero_eq_eval_zero]
      have hS0_ne : S.coeff 0 ≠ 0 := by
        intro hS0
        have : P.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero, hP0, hS0, zero_mul]
        exact hP0_ne (by omega) this
      have hc0_sq : (S.coeff 0) ^ 2 = a ^ 2 := by
        have h0 := congr_arg (fun p => p.coeff 0) h2
        dsimp only at h0
        unfold l3PolyNum at h0
        simp only [coeff_add, coeff_sub, Polynomial.mul_coeff_zero, pow_two, pow_three,
          hQ0, hQ'0, mul_zero, zero_mul, sub_zero, zero_add, hP0] at h0
        have hNr_c0 : (kovacicNum k a).coeff 0 = a ^ 2 := by
          rw [coeff_zero_eq_eval_zero]; exact hNr0
        have hX_c0 : (X : Polynomial ℂ).coeff 0 = 0 := by simp
        rw [hNr_c0, hX_c0] at h0
        simp only [zero_mul, add_zero] at h0
        have hfac : (S.coeff 0 * (Q₀.coeff 0) ^ 3) * ((S.coeff 0) ^ 2 - a ^ 2) = 0 := by
          linear_combination h0
        have hne : S.coeff 0 * (Q₀.coeff 0) ^ 3 ≠ 0 :=
          mul_ne_zero hS0_ne (pow_ne_zero 3 hq0_ne)
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)
      have hc1_rel : 2 * a ^ 2 * S.coeff 1 = 4 * a ^ 2 + 2 * a * S.coeff 0 := by
        have h1 := congr_arg (fun p => p.coeff 1) h2
        dsimp only at h1
        have hNr_c0 : (kovacicNum k a).coeff 0 = a ^ 2 := by
          rw [coeff_zero_eq_eval_zero]; exact hNr0
        have hNr_c1 : (kovacicNum k a).coeff 1 = 2 * a := by
          unfold kovacicNum
          simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
          norm_num
        have hMr_c0 : (kovacicDerivNum2 k a).coeff 0 = -2 * a ^ 2 := by
          rw [coeff_zero_eq_eval_zero]; exact hMr0
        have hlhs : (l3PolyNum P Q).coeff 1 =
            3 * (P.coeff 0) ^ 2 * P.coeff 1 - 3 * (P.coeff 0) ^ 2 * (derivative Q).coeff 1 := by
          unfold l3PolyNum
          simp only [coeff_add, coeff_sub, pow_two, pow_three, Polynomial.mul_coeff_one, Polynomial.mul_coeff_zero,
            coeff_ofNat_mul, hQ0, hQ1, hQ'0, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
          ring
        have hrhs : (Q₀ ^ 2 * (kovacicNum k a * P + X * kovacicDerivNum2 k a * Q₀)).coeff 1 =
            (Q₀.coeff 0) ^ 2 * (a ^ 2 * P.coeff 1 + 2 * a * P.coeff 0 - 2 * a ^ 2 * Q₀.coeff 0) +
            2 * Q₀.coeff 0 * Q₀.coeff 1 * (a ^ 2 * P.coeff 0) := by
          simp only [pow_two, Polynomial.mul_coeff_one, Polynomial.mul_coeff_zero, coeff_add, hNr_c0, hNr_c1, hMr_c0,
            coeff_X_zero, coeff_X_one, zero_mul, one_mul, zero_add, add_zero]
          ring
        rw [hlhs, hrhs, hP0, hP1, hQ'1] at h1
        have hfac : (Q₀.coeff 0) ^ 3 * (2 * a ^ 2 * S.coeff 1 - (4 * a ^ 2 + 2 * a * S.coeff 0)) = 0 := by
          linear_combination h1 - 3 * (Q₀.coeff 0) ^ 2 * (S.coeff 0 * Q₀.coeff 1 + S.coeff 1 * Q₀.coeff 0 -
            2 * Q₀.coeff 0) * hc0_sq
        have h0' := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 3 hq0_ne)
        exact sub_eq_zero.mp h0'
      have hc0_cases : S.coeff 0 = a ∨ S.coeff 0 = -a := by
        have h : (S.coeff 0 - a) * (S.coeff 0 + a) = 0 := by linear_combination hc0_sq
        rcases mul_eq_zero.mp h with h1 | h2
        · left; exact sub_eq_zero.mp h1
        · right; linear_combination h2
      rcases hc0_cases with hc0 | hc0
      · left
        refine ⟨hc0, ?_⟩
        rw [hc0] at hc1_rel
        have h : (2 * a ^ 2) * (S.coeff 1 - 3) = 0 := by linear_combination hc1_rel
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha_ne)))
      · right
        refine ⟨hc0, ?_⟩
        rw [hc0] at hc1_rel
        have h : (2 * a ^ 2) * (S.coeff 1 - 1) = 0 := by linear_combination hc1_rel
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha_ne)))
  -- Step 6: Analyze z = ∞ via analyze_infinity.
  set d := Q₀.natDegree
  set d₁ := Q₁.natDegree
  set d₂ := Q₂.natDegree
  have hd_split : d = d₁ + d₂ := by
    rw [show d = Q₀.natDegree from rfl, hQ₀_split, natDegree_mul hQ₁_ne hQ₂_ne]
  set q := Q.natDegree
  have hq_eq : q = m + d := by
    rw [show q = Q.natDegree from rfl, hQ_fac, natDegree_mul (pow_ne_zero m X_ne_zero) hQ₀_ne,
      natDegree_X_pow]
  have hq_pos : 1 ≤ q := by omega
  obtain ⟨hP_deg, hAB_inf⟩ := analyze_infinity ha_ne hQ_ne hq_pos heq
  set qL : ℂ := Q.coeff q
  set qL1 : ℂ := Q.coeff (q - 1)
  set pL : ℂ := P.coeff q
  set pL1 : ℂ := P.coeff (q - 1)
  have hqL_ne : qL ≠ 0 := leadingCoeff_ne_zero.mpr hQ_ne
  set Ainf : ℂ := pL / qL
  set Binf : ℂ := (pL1 - Ainf * qL1) / qL
  change (Ainf = 0 ∧ Binf = 0) ∨ (Ainf = a ∧ Binf = -1) ∨ (Ainf = -a ∧ Binf = 1) at hAB_inf
  have hpL_eq : pL = Ainf * qL := by simp [Ainf, div_mul_cancel₀ _ hqL_ne]
  have hpL1_eq : pL1 = Ainf * qL1 + Binf * qL := by
    simp [Binf, div_mul_cancel₀ _ hqL_ne]
  -- Step 7: Relate Ainf, Binf to S and R_fin = d₁ + 2 * d₂.
  have hRQ_deg : R_Q.natDegree ≤ d - 1 := by
    have h1 : (derivative Q₁ * Q₂).natDegree ≤ d - 1 := by
      by_cases hd1 : d₁ = 0
      · have hQ1' : derivative Q₁ = 0 := by
          rw [eq_C_of_natDegree_eq_zero hd1, derivative_C]
        simp [hQ1']
      · have := natDegree_mul_le_of_le (natDegree_derivative_le Q₁) (le_refl d₂)
        omega
    have h2 : (2 * Q₁ * derivative Q₂).natDegree ≤ d - 1 := by
      by_cases hd2 : d₂ = 0
      · have hQ2' : derivative Q₂ = 0 := by
          rw [eq_C_of_natDegree_eq_zero hd2, derivative_C]
        simp [hQ2']
      · have h2a : (2 * Q₁).natDegree ≤ d₁ := natDegree_two_mul_le Q₁
        have := natDegree_mul_le_of_le h2a (natDegree_derivative_le Q₂)
        omega
    exact le_trans (natDegree_add_le _ _) (max_le h1 h2)
  have hS_deg : S.natDegree ≤ m := by
    by_cases hS0 : S = 0
    · simp [hS0]
    · have hSQ0 : (S * Q₀).natDegree ≤ m + d := by
        have hre : S * Q₀ = P - X ^ m * R_Q := by linear_combination -hP_eq
        rw [hre]
        have hXmRQ : (X ^ m * R_Q).natDegree ≤ m + d := by
          have := natDegree_mul_le_of_le (natDegree_X_pow (R := ℂ) m).le hRQ_deg; omega
        exact le_trans (natDegree_sub_le _ _) (max_le (by omega) hXmRQ)
      rw [natDegree_mul hS0 hQ₀_ne] at hSQ0
      omega
  have hqL_val : qL = Q₀.coeff d := by
    simp only [qL, hq_eq, hQ_fac, add_comm m d, coeff_X_pow_mul]
  have hqL1_val : qL1 = coeffPrev Q₀ d := by
    simp only [qL1, hq_eq, hQ_fac, coeffPrev]
    by_cases hd0 : d = 0
    · simp only [hd0, add_zero, ↓reduceIte]
      rw [coeff_X_pow_mul']
      have : ¬ m ≤ m - 1 := by omega
      simp [this]
    · simp only [hd0, ↓reduceIte]
      rw [show m + d - 1 = (d - 1) + m by omega, coeff_X_pow_mul]
  have hAinf_S : Ainf = S.coeff m := by
    have hpL_val : pL = S.coeff m * Q₀.coeff d := by
      simp only [pL, hq_eq, hP_eq, coeff_add]
      have h1 : (S * Q₀).coeff (m + d) = S.coeff m * Q₀.coeff d :=
        Polynomial.coeff_mul_of_natDegree_le hS_deg (le_refl d)
      have h2 : (X ^ m * R_Q).coeff (m + d) = 0 := by
        rw [add_comm m d, coeff_X_pow_mul]
        by_cases hd0 : d = 0
        · have h1' : derivative Q₁ = 0 := by
            rw [eq_C_of_natDegree_eq_zero (by omega : d₁ = 0), derivative_C]
          have h2' : derivative Q₂ = 0 := by
            rw [eq_C_of_natDegree_eq_zero (by omega : d₂ = 0), derivative_C]
          simp [R_Q, h1', h2']
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h1, h2, add_zero]
    rw [hpL_val, hqL_val] at hpL_eq
    exact mul_right_cancel₀ (by rwa [← hqL_val]) hpL_eq.symm
  have hBinf_rel : Binf = S.coeff (m - 1) + ((d₁ + 2 * d₂ : ℕ) : ℂ) := by
    have hXmRQ_coeff : (X ^ m * R_Q).coeff (m + d - 1) =
        ((d₁ + 2 * d₂ : ℕ) : ℂ) * Q₀.coeff d := by
      by_cases hd0 : d = 0
      · have hd1 : d₁ = 0 := by omega
        have hd2 : d₂ = 0 := by omega
        have h1' : derivative Q₁ = 0 := by rw [eq_C_of_natDegree_eq_zero hd1, derivative_C]
        have h2' : derivative Q₂ = 0 := by rw [eq_C_of_natDegree_eq_zero hd2, derivative_C]
        simp [R_Q, h1', h2', hd1, hd2]
      · rw [show m + d - 1 = (d - 1) + m by omega, coeff_X_pow_mul]
        have hQ0_lc : Q₀.coeff d = Q₁.coeff d₁ * Q₂.coeff d₂ := by
          rw [hQ₀_split, hd_split, Polynomial.coeff_mul_of_natDegree_le (le_refl d₁) (le_refl d₂)]
        have ht1 : (derivative Q₁ * Q₂).coeff (d - 1) = (d₁ : ℂ) * Q₁.coeff d₁ * Q₂.coeff d₂ := by
          by_cases hd1 : d₁ = 0
          · have h1' : derivative Q₁ = 0 := by rw [eq_C_of_natDegree_eq_zero hd1, derivative_C]
            simp [h1', hd1]
          · rw [show d - 1 = (d₁ - 1) + d₂ by omega,
              Polynomial.coeff_mul_of_natDegree_le (natDegree_derivative_le Q₁) (le_refl d₂),
              coeff_derivative, show d₁ - 1 + 1 = d₁ by omega]
            have hcast : ((d₁ - 1 : ℕ) : ℂ) + 1 = (d₁ : ℂ) := by norm_cast; omega
            rw [hcast]; ring
        have ht2 : (2 * Q₁ * derivative Q₂).coeff (d - 1) =
            2 * (d₂ : ℂ) * Q₁.coeff d₁ * Q₂.coeff d₂ := by
          by_cases hd2 : d₂ = 0
          · have h2' : derivative Q₂ = 0 := by rw [eq_C_of_natDegree_eq_zero hd2, derivative_C]
            simp [h2', hd2]
          · have hre : 2 * Q₁ * derivative Q₂ = C (2 : ℂ) * (Q₁ * derivative Q₂) := by
              simp [map_ofNat]; ring
            rw [hre, coeff_C_mul, show d - 1 = d₁ + (d₂ - 1) by omega,
              Polynomial.coeff_mul_of_natDegree_le (le_refl d₁) (natDegree_derivative_le Q₂),
              coeff_derivative, show d₂ - 1 + 1 = d₂ by omega]
            have hcast : ((d₂ - 1 : ℕ) : ℂ) + 1 = (d₂ : ℂ) := by norm_cast; omega
            rw [hcast]; ring
        simp only [R_Q, coeff_add, ht1, ht2, hQ0_lc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        ring
    have hpL1_val : pL1 = S.coeff (m - 1) * Q₀.coeff d + S.coeff m * coeffPrev Q₀ d +
        ((d₁ + 2 * d₂ : ℕ) : ℂ) * Q₀.coeff d := by
      simp only [pL1, hq_eq, hP_eq, coeff_add, hXmRQ_coeff]
      rw [coeff_mul_sub_one_of_natDegree_le (by omega) hS_deg (le_refl d)]
      simp only [coeffPrev, hm_ne0, ↓reduceIte]
    rw [hpL1_val, hqL_val, hqL1_val, hAinf_S] at hpL1_eq
    have hfac : (Binf - (S.coeff (m - 1) + ((d₁ + 2 * d₂ : ℕ) : ℂ))) * Q₀.coeff d = 0 := by
      linear_combination -hpL1_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (by rwa [← hqL_val]))
  -- Step 8: Only possible solution is m = 2, d = 0, S = -a + X - a X^2.
  have hBinf_re : Binf.re ≤ 1 := by
    rcases hAB_inf with ⟨_, hB⟩ | ⟨_, hB⟩ | ⟨_, hB⟩ <;> simp [hB]
  have hfinal : m = 2 ∧ d₁ = 0 ∧ d₂ = 0 ∧ S.coeff 0 = -a ∧ S.coeff 1 = 1 ∧ S.coeff 2 = -a := by
    rcases hB0_cases with ⟨hm1, hS0⟩ | ⟨hm2, hcases⟩
    · rw [hm1, Nat.sub_self, hS0] at hBinf_rel
      have hre := congr_arg Complex.re hBinf_rel
      simp at hre
      linarith
    · rcases hcases with ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩
      · rw [hm2, show 2 - 1 = 1 by rfl, hc1] at hBinf_rel
        have hre := congr_arg Complex.re hBinf_rel
        simp at hre
        linarith
      · rw [hm2, show 2 - 1 = 1 by rfl, hc1] at hBinf_rel
        have hre := congr_arg Complex.re hBinf_rel
        simp at hre
        have hd12 : d₁ + 2 * d₂ = 0 := by
          have : (d₁ : ℝ) + 2 * (d₂ : ℝ) ≤ 0 := by linarith
          have h1 : (0 : ℝ) ≤ (d₁ : ℝ) := Nat.cast_nonneg d₁
          have h2 : (0 : ℝ) ≤ (d₂ : ℝ) := Nat.cast_nonneg d₂
          have hd1_r : (d₁ : ℝ) = 0 := by linarith
          have hd2_r : (d₂ : ℝ) = 0 := by linarith
          have hd1_0 : d₁ = 0 := Nat.cast_eq_zero.mp hd1_r
          have hd2_0 : d₂ = 0 := Nat.cast_eq_zero.mp hd2_r
          omega
        have hd1_0 : d₁ = 0 := by omega
        have hd2_0 : d₂ = 0 := by omega
        have hB1 : Binf = 1 := by rw [hBinf_rel, hd12]; simp
        have hA_val : Ainf = -a := by
          rcases hAB_inf with ⟨_, hB⟩ | ⟨_, hB⟩ | ⟨hA, _⟩
          · rw [hB] at hB1; norm_num at hB1
          · rw [hB] at hB1; norm_num at hB1
          · exact hA
        have hc2 : S.coeff 2 = -a := by rw [← hA_val, hAinf_S, hm2]
        exact ⟨hm2, hd1_0, hd2_0, hc0, hc1, hc2⟩
  -- Step 9: Evaluate heq at z = 1 to get 2 * a * k^2 = 0, contradiction!
  rcases hfinal with ⟨hm2, hd1_0, hd2_0, hc0, hc1, hc2⟩
  have hd0 : d = 0 := by omega
  set q0 : ℂ := Q₀.coeff 0
  have hQ₀_const : Q₀ = C q0 := eq_C_of_natDegree_eq_zero hd0
  have hRQ_zero : R_Q = 0 := by
    have h1' : derivative Q₁ = 0 := by rw [eq_C_of_natDegree_eq_zero hd1_0, derivative_C]
    have h2' : derivative Q₂ = 0 := by rw [eq_C_of_natDegree_eq_zero hd2_0, derivative_C]
    simp [R_Q, h1', h2']
  have hS_form : S = C (-a) + X + C (-a) * X ^ 2 := by
    ext n
    rcases n with _ | _ | _ | n
    · simp [hc0]
    · simp [hc1]
    · simp [hc2, coeff_X]
    · have hgt : S.natDegree < n + 3 := by omega
      rw [coeff_eq_zero_of_natDegree_lt hgt]
      simp [coeff_X_pow, coeff_X]
  have hP_explicit : P = C q0 * (C (-a) + X + C (-a) * X ^ 2) := by
    rw [hP_eq, hRQ_zero, mul_zero, add_zero, hS_form, hQ₀_const]; ring
  have hQ_explicit : Q = C q0 * X ^ 2 := by
    rw [hQ_fac, hm2, hQ₀_const]; ring
  have hP'_explicit : derivative P = C q0 * (1 + C (-2 * a) * X) := by
    rw [hP_explicit, derivative_mul, derivative_C, zero_mul, zero_add]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X, derivative_X_pow,
      zero_mul, zero_add, mul_one, Nat.cast_ofNat, pow_one, map_mul, map_neg, map_ofNat]
    ring
  have hP''_explicit : derivative (derivative P) = C q0 * C (-2 * a) := by
    rw [hP'_explicit, derivative_mul, derivative_C, zero_mul, zero_add]
    simp only [derivative_add, derivative_one, derivative_mul, derivative_C, derivative_X,
      zero_mul, zero_add, mul_one]
  have hQ'_explicit : derivative Q = C q0 * (2 * X) := by
    rw [hQ_explicit, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow]
    simp only [Nat.cast_ofNat, Nat.add_sub_cancel, pow_one, map_ofNat]
    ring
  have hQ''_explicit : derivative (derivative Q) = C q0 * 2 := by
    rw [hQ'_explicit, derivative_mul, derivative_C, zero_mul, zero_add, derivative_mul,
      derivative_ofNat, derivative_X, zero_mul, zero_add, mul_one]
  have heval1 := congr_arg (eval 1) heq
  unfold l3PolyNum kovacicNum kovacicDerivNum2 at heval1
  rw [hP''_explicit, hP'_explicit, hQ''_explicit, hQ'_explicit, hP_explicit, hQ_explicit] at heval1
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_ofNat, eval_C, eval_X, eval_one,
    one_pow, mul_one, one_mul] at heval1
  have hfac : q0 ^ 3 * (2 * a * k ^ 2) = 0 := by linear_combination heval1
  have hq0_ne : q0 ≠ 0 := by simpa [q0, coeff_zero_eq_eval_zero] using hQ₀_0
  have h2ak2 : 2 * a * k ^ 2 = 0 := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 3 hq0_ne)
  have hne : (2 : ℂ) * a * k ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) ha_ne) (pow_ne_zero 2 hk_ne)
  exact absurd h2ak2 hne

end DG26.ProofT1Case2

