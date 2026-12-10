import TheoremStatements
import KovacicCommon

/-!
# Complete Formal Proof of Theorem 5, Kovacic Case 2 (`bessel0Potential`)

Proves `theorem5_case2_full` directly against the immutable `TheoremStatements.lean` (`Statements/`)
using a purely algebraic polynomial reduction over `ℂ[X]`.
-/

namespace DG26.ProofT5Case2

open DG26.TheoremStatements DG26.KovacicCommon Polynomial

/-- Full cleared-denominator polynomial for `kovacicL3LogDeriv bessel0Potential (P/Q) = 0`. -/
private noncomputable def bessel0L3Poly (P Q : Polynomial ℂ) : Polynomial ℂ :=
  X ^ 3 * l3PolyNum P Q + (4 * X ^ 3 + X) * P * Q ^ 2 - Q ^ 3

private lemma deriv_bessel0Potential {x : ℂ} (hx : x ≠ 0) :
    deriv bessel0Potential x = 1 / (2 * x ^ 3) := by
  have hpow : HasDerivAt (fun w : ℂ => w ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
  have h4pow : HasDerivAt (fun w : ℂ => 4 * w ^ 2) (4 * (2 * x ^ (2 - 1))) x :=
    hpow.const_mul 4
  have h4x2 : (4 : ℂ) * x ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hx)
  have hinv : HasDerivAt (fun w : ℂ => (4 * w ^ 2)⁻¹)
      (-(4 * (2 * x ^ (2 - 1))) / (4 * x ^ 2) ^ 2) x :=
    h4pow.inv h4x2
  have hdiv : HasDerivAt (fun w : ℂ => 1 / (4 * w ^ 2))
      (-(4 * (2 * x ^ (2 - 1))) / (4 * x ^ 2) ^ 2) x := by
    simpa [one_div] using hinv
  have hsub : HasDerivAt bessel0Potential
      (0 - (-(4 * (2 * x ^ (2 - 1))) / (4 * x ^ 2) ^ 2)) x :=
    (hasDerivAt_const x (-1 : ℂ)).sub hdiv
  rw [hsub.deriv]
  field_simp [hx]
  ring

private lemma coprime_l3_poly_reduction (P Q : Polynomial ℂ) (hQ : Q ≠ 0)
    (hl3 : ∀ x : ℂ, x ≠ 0 → Q.eval x ≠ 0 →
      kovacicL3LogDeriv bessel0Potential (fun w => P.eval w / Q.eval w) x = 0) :
    ∃ P₁ Q₁ : Polynomial ℂ, Q₁ ≠ 0 ∧ IsCoprime P₁ Q₁ ∧ bessel0L3Poly P₁ Q₁ = 0 := by
  obtain ⟨g, P₁, Q₁, _, hQ₁_ne, hP, hQ₁, hcop⟩ := exists_coprime_div_gcd P Q hQ
  have hFXQ_eval : ∀ x : ℂ, (bessel0L3Poly P₁ Q₁ * X * Q).eval x = 0 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hQx : Q.eval x = 0
      · simp [hQx]
      · have hgx : g.eval x ≠ 0 := by
          intro h0
          apply hQx
          rw [hQ₁, eval_mul, h0, zero_mul]
        have hQ₁x : Q₁.eval x ≠ 0 := by
          intro h0
          apply hQx
          rw [hQ₁, eval_mul, h0, mul_zero]
        have hgmem : ∀ᶠ w in nhds x, g.eval w ≠ 0 :=
          (g.hasDerivAt x).continuousAt.eventually_ne hgx
        have hev : (fun w => P.eval w / Q.eval w) =ᶠ[nhds x]
            (fun w => P₁.eval w / Q₁.eval w) := by
          filter_upwards [hgmem] with w hw
          rw [hP, hQ₁, eval_mul, eval_mul, mul_div_mul_left _ _ hw]
        have h0 := hl3 x hx hQx
        unfold kovacicL3LogDeriv at h0
        have hx_eq : P.eval x / Q.eval x = P₁.eval x / Q₁.eval x := hev.eq_of_nhds
        rw [hev.iteratedDeriv_eq 2, hev.deriv_eq] at h0
        dsimp only at h0
        rw [hx_eq, iteratedDeriv_two_div_poly P₁ Q₁ hQ₁x, (hasDerivAt_eval_div P₁ Q₁ hQ₁x).deriv,
            deriv_bessel0Potential hx, bessel0Potential] at h0
        have hpoly0 : (bessel0L3Poly P₁ Q₁).eval x = 0 := by
          set p := P₁.eval x
          set p' := (derivative P₁).eval x
          set p'' := (derivative (derivative P₁)).eval x
          set q := Q₁.eval x
          set q' := (derivative Q₁).eval x
          set q'' := (derivative (derivative Q₁)).eval x
          have ht1 : x ^ 3 * q ^ 3 *
              ((p'' * q ^ 2 - 2 * p' * q' * q - p * q'' * q + 2 * p * q' ^ 2) / q ^ 3) =
              x ^ 3 * (p'' * q ^ 2 - 2 * p' * q' * q - p * q'' * q + 2 * p * q' ^ 2) := by
            field_simp [hQ₁x]; ring
          have ht2 : x ^ 3 * q ^ 3 * (3 * (p / q) * ((p' * q - p * q') / q ^ 2)) =
              x ^ 3 * (3 * p * (p' * q - p * q')) := by
            field_simp [hQ₁x]; ring
          have ht3 : x ^ 3 * q ^ 3 * (p / q) ^ 3 = x ^ 3 * p ^ 3 := by
            field_simp [hQ₁x]; ring
          have ht4 : x ^ 3 * q ^ 3 * ((4 * -1 - 4 * (1 / (4 * x ^ 2))) * (p / q)) =
              -((4 * x ^ 3 + x) * p * q ^ 2) := by
            field_simp [hx, hQ₁x]; ring
          have ht5 : x ^ 3 * q ^ 3 * (2 * (1 / (2 * x ^ 3))) = q ^ 3 := by
            field_simp [hx]; ring
          have hmul := congr_arg (fun t : ℂ => x ^ 3 * q ^ 3 * t) h0
          simp only [mul_sub, mul_add, mul_zero] at hmul
          rw [ht1, ht2, ht3, ht4, ht5] at hmul
          simp only [bessel0L3Poly, l3PolyNum, eval_add, eval_sub, eval_mul, eval_pow, eval_X,
            eval_ofNat]
          linear_combination hmul
        simp [hpoly0]
  have hFXQ : bessel0L3Poly P₁ Q₁ * X * Q = 0 :=
    Polynomial.funext (fun x => by simpa using hFXQ_eval x)
  have hFX : bessel0L3Poly P₁ Q₁ * X = 0 := (mul_eq_zero.mp hFXQ).resolve_right hQ
  have hF : bessel0L3Poly P₁ Q₁ = 0 := (mul_eq_zero.mp hFX).resolve_right X_ne_zero
  exact ⟨P₁, Q₁, hQ₁_ne, hcop, hF⟩

/-- Structural factorization of `Q` and `P` from `bessel0L3Poly P Q = 0` and `IsCoprime P Q`. -/
private lemma factor_Q_and_P (P Q : Polynomial ℂ) (hQ : Q ≠ 0) (hcop : IsCoprime P Q)
    (heq : bessel0L3Poly P Q = 0) :
    ∃ (Q₀ Q₁ Q₂ T R : Polynomial ℂ),
      Q = X * Q₀ ∧ Q₀ = Q₁ * Q₂ ∧ Q₀ ≠ 0 ∧ Q₁ ≠ 0 ∧ Q₂ ≠ 0 ∧
      P = T * Q + R ∧
      R.natDegree ≤ Q₀.natDegree ∧
      R.coeff Q₀.natDegree = ((1 + Q₁.natDegree + 2 * Q₂.natDegree : ℕ) : ℂ) * Q.leadingCoeff := by
  -- Step 1: Q(0) = 0, so Q = X * Q₀
  have hQ0 : Q.eval 0 = 0 := by
    have h0 := congr_arg (fun p : Polynomial ℂ => p.eval 0) heq
    simp only [bessel0L3Poly, eval_zero, eval_sub, eval_add, eval_mul, eval_pow, eval_X] at h0
    have hcube : (Q.eval 0) ^ 3 = 0 := by linear_combination -h0
    exact pow_eq_zero hcube
  have hX_dvd : X ∣ Q := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero Q).trans hQ0)
  obtain ⟨Q₀, hQ_eq⟩ := hX_dvd
  have hQ₀_ne : Q₀ ≠ 0 := fun h => hQ (by rw [hQ_eq, h, mul_zero])
  -- Coprimality with X and Q₀
  have hcop_X : IsCoprime P X := (hQ_eq ▸ hcop).of_mul_right_left
  have hcop_Q₀ : IsCoprime P Q₀ := (hQ_eq ▸ hcop).of_mul_right_right
  have hP0_ne : P.eval 0 ≠ 0 := by
    rcases hcop_X with ⟨u, v, huv⟩
    intro h0
    have hv := congr_arg (fun p : Polynomial ℂ => p.eval 0) huv
    simp [h0] at hv
  -- Step 2: Cancel X^3 from bessel0L3Poly P (X * Q₀) = 0
  have heq₁ : l3PolyNum P (X * Q₀) + (4 * X ^ 2 + 1) * P * Q₀ ^ 2 - Q₀ ^ 3 = 0 := by
    have hX3 : (X : Polynomial ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 X_ne_zero
    apply mul_left_cancel₀ hX3
    rw [mul_zero]
    rw [hQ_eq] at heq
    unfold bessel0L3Poly at heq
    linear_combination heq
  -- Step 3: Evaluate heq₁ at 0 to obtain (P(0) - Q₀(0))^3 = 0, hence P(0) = Q₀(0) ≠ 0
  have hQ'_eq : derivative (X * Q₀) = Q₀ + X * derivative Q₀ := by
    rw [derivative_mul, derivative_X, one_mul]
  have hP0_eq_Q₀0 : P.eval 0 = Q₀.eval 0 := by
    have h0 := congr_arg (fun p : Polynomial ℂ => p.eval 0) heq₁
    unfold l3PolyNum at h0
    rw [hQ'_eq] at h0
    simp only [eval_zero, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat,
      eval_one] at h0
    have hcube : (P.eval 0 - Q₀.eval 0) ^ 3 = 0 := by linear_combination h0
    have hsub : P.eval 0 - Q₀.eval 0 = 0 := pow_eq_zero hcube
    linear_combination hsub
  have hQ₀0_ne : Q₀.eval 0 ≠ 0 := by rw [← hP0_eq_Q₀0]; exact hP0_ne
  -- Step 4: Q₀ ∣ P * (P - X * Q₀') * (P - 2 * X * Q₀'), hence Q₀ ∣ (P - X * Q₀') * (P - 2 * X * Q₀')
  have hQ₀_dvd_prod : Q₀ ∣ (P - X * derivative Q₀) * (P - 2 * X * derivative Q₀) := by
    have hdvd_mul : Q₀ ∣ P * ((P - X * derivative Q₀) * (P - 2 * X * derivative Q₀)) := by
      refine ⟨-(derivative (derivative P) * X ^ 2 * Q₀ -
        P * X * derivative (Q₀ + X * derivative Q₀) -
        2 * derivative P * X * (Q₀ + X * derivative Q₀) + 2 * P * Q₀ +
        4 * P * X * derivative Q₀ + 3 * P * derivative P * X - 3 * P ^ 2 +
        (4 * X ^ 2 + 1) * P * Q₀ - Q₀ ^ 2), ?_⟩
      unfold l3PolyNum at heq₁
      rw [hQ'_eq] at heq₁
      linear_combination heq₁
    exact hcop_Q₀.symm.dvd_of_dvd_mul_left hdvd_mul
  -- Step 5: Split Q₀ = Q₁ * Q₂ via Q₁ = gcd(Q₀, P - X * Q₀')
  letI := EuclideanDomain.gcdMonoid (Polynomial ℂ)
  set Q₁ : Polynomial ℂ := gcd (P - X * derivative Q₀) Q₀
  set R₁ : Polynomial ℂ := (P - X * derivative Q₀) / Q₁
  set Q₂ : Polynomial ℂ := Q₀ / Q₁
  have hQ₁_ne : Q₁ ≠ 0 := fun h => hQ₀_ne ((gcd_eq_zero_iff _ _).mp h).2
  have hQ₀_eq : Q₀ = Q₁ * Q₂ := (EuclideanDomain.mul_div_cancel' hQ₁_ne (gcd_dvd_right _ _)).symm
  have hR₁_eq : P - X * derivative Q₀ = Q₁ * R₁ :=
    (EuclideanDomain.mul_div_cancel' hQ₁_ne (gcd_dvd_left _ _)).symm
  have hQ₂_ne : Q₂ ≠ 0 := fun h => hQ₀_ne (by rw [hQ₀_eq, h, mul_zero])
  have hcop_Q₂_R₁ : IsCoprime Q₂ R₁ := (isCoprime_div_gcd_div_gcd hQ₀_ne).symm
  have hQ₂_dvd : Q₂ ∣ P - 2 * X * derivative Q₀ := by
    have h1 : Q₂ ∣ R₁ * (P - 2 * X * derivative Q₀) := by
      rcases hQ₀_dvd_prod with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      apply mul_left_cancel₀ hQ₁_ne
      calc
        Q₁ * (R₁ * (P - 2 * X * derivative Q₀))
            = (Q₁ * R₁) * (P - 2 * X * derivative Q₀) := by ring
        _ = (P - X * derivative Q₀) * (P - 2 * X * derivative Q₀) := by rw [← hR₁_eq]
        _ = Q₀ * k := hk
        _ = Q₁ * (Q₂ * k) := by rw [hQ₀_eq, mul_assoc]
    exact hcop_Q₂_R₁.dvd_of_dvd_mul_left h1
  -- Show IsCoprime Q₁ Q₂
  have hcop_Q₁_Q₂ : IsCoprime Q₁ Q₂ := by
    set g : Polynomial ℂ := EuclideanDomain.gcd Q₁ Q₂ with hg_def
    have hg_Q₁ : g ∣ Q₁ := EuclideanDomain.gcd_dvd_left Q₁ Q₂
    have hg_Q₂ : g ∣ Q₂ := EuclideanDomain.gcd_dvd_right Q₁ Q₂
    have hg_P1 : g ∣ P - X * derivative Q₀ := dvd_trans hg_Q₁ ⟨R₁, hR₁_eq⟩
    have hg_P2 : g ∣ P - 2 * X * derivative Q₀ := dvd_trans hg_Q₂ hQ₂_dvd
    have hg_P : g ∣ P := by
      rcases hg_P1 with ⟨a, ha⟩
      rcases hg_P2 with ⟨b, hb⟩
      refine ⟨2 * a - b, ?_⟩
      linear_combination 2 * ha - hb
    have hg_Q₀ : g ∣ Q₀ := dvd_trans hg_Q₁ ⟨Q₂, hQ₀_eq⟩
    have hg_unit : g ∣ 1 := by
      rcases hcop_Q₀ with ⟨u, v, huv⟩
      rcases hg_P with ⟨a, ha⟩
      rcases hg_Q₀ with ⟨b, hb⟩
      refine ⟨u * a + v * b, ?_⟩
      linear_combination huv.symm + u * ha + v * hb
    rcases hg_unit with ⟨inv_g, hinv⟩
    have hbez : g = Q₁ * EuclideanDomain.gcdA Q₁ Q₂ + Q₂ * EuclideanDomain.gcdB Q₁ Q₂ := by
      rw [hg_def]
      exact EuclideanDomain.gcd_eq_gcd_ab Q₁ Q₂
    refine ⟨inv_g * EuclideanDomain.gcdA Q₁ Q₂, inv_g * EuclideanDomain.gcdB Q₁ Q₂, ?_⟩
    linear_combination -hinv - inv_g * hbez
  -- Step 6: Express P = X * Q₁' * Q₂ + 2 * X * Q₁ * Q₂' + S * Q₀
  set H : Polynomial ℂ := X * derivative Q₁ * Q₂ + 2 * X * Q₁ * derivative Q₂
  have hQ₀'_eq : derivative Q₀ = derivative Q₁ * Q₂ + Q₁ * derivative Q₂ := by
    rw [hQ₀_eq, derivative_mul]
  have hQ₁_dvd_PH : Q₁ ∣ P - H := by
    refine ⟨R₁ - X * derivative Q₂, ?_⟩
    have : P - H = (P - X * derivative Q₀) - X * Q₁ * derivative Q₂ := by
      rw [hQ₀'_eq]; ring
    rw [this, hR₁_eq]
    ring
  have hQ₂_dvd_PH : Q₂ ∣ P - H := by
    rcases hQ₂_dvd with ⟨R₂, hR₂⟩
    refine ⟨R₂ + X * derivative Q₁, ?_⟩
    have : P - H = (P - 2 * X * derivative Q₀) + X * derivative Q₁ * Q₂ := by
      rw [hQ₀'_eq]; ring
    rw [this, hR₂]
    ring
  have hQ₀_dvd_PH : Q₀ ∣ P - H := by
    rw [hQ₀_eq]
    exact hcop_Q₁_Q₂.mul_dvd hQ₁_dvd_PH hQ₂_dvd_PH
  obtain ⟨S, hS_eq⟩ := hQ₀_dvd_PH
  have hP_eq_HS : P = H + S * Q₀ := by linear_combination hS_eq
  -- Evaluate at 0: S(0) = 1
  have hS0 : S.eval 0 = 1 := by
    have h0 := congr_arg (fun p : Polynomial ℂ => p.eval 0) hP_eq_HS
    simp only [H, eval_add, eval_mul, eval_X, zero_mul, add_zero, zero_add] at h0
    rw [hP0_eq_Q₀0] at h0
    have hsub : (S.eval 0 - 1) * Q₀.eval 0 = 0 := by linear_combination -h0
    have hs1 : S.eval 0 - 1 = 0 := (mul_eq_zero.mp hsub).resolve_right hQ₀0_ne
    linear_combination hs1
  have hX_dvd_S : X ∣ S - 1 := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub, eval_one, hS0, sub_self]
  obtain ⟨T, hT_eq⟩ := hX_dvd_S
  set R : Polynomial ℂ := H + Q₀
  have hP_eq_TR : P = T * Q + R := by
    have hS1 : S = 1 + X * T := by linear_combination hT_eq
    rw [hP_eq_HS, hS1, hQ_eq]
    ring
  -- Step 7: Degree and leading coefficient of R
  have hd_eq : Q₀.natDegree = Q₁.natDegree + Q₂.natDegree := by
    rw [hQ₀_eq, natDegree_mul hQ₁_ne hQ₂_ne]
  have h1_deg : (X * derivative Q₁ * Q₂).natDegree ≤ Q₀.natDegree := by
    by_cases h1 : Q₁.natDegree = 0
    · have : derivative Q₁ = 0 := by rw [eq_C_of_natDegree_eq_zero h1, derivative_C]
      simp [this]
    · have hd1 : (derivative Q₁).natDegree ≤ Q₁.natDegree - 1 := natDegree_derivative_le Q₁
      calc (X * derivative Q₁ * Q₂).natDegree
          ≤ (X * derivative Q₁).natDegree + Q₂.natDegree := natDegree_mul_le
        _ ≤ X.natDegree + (derivative Q₁).natDegree + Q₂.natDegree := by
            have := natDegree_mul_le (p := X) (q := derivative Q₁); omega
        _ ≤ 1 + (Q₁.natDegree - 1) + Q₂.natDegree := by simp; omega
        _ = Q₀.natDegree := by omega
  have h2_deg : (2 * X * Q₁ * derivative Q₂).natDegree ≤ Q₀.natDegree := by
    by_cases h2 : Q₂.natDegree = 0
    · have : derivative Q₂ = 0 := by rw [eq_C_of_natDegree_eq_zero h2, derivative_C]
      simp [this]
    · have hd2 : (derivative Q₂).natDegree ≤ Q₂.natDegree - 1 := natDegree_derivative_le Q₂
      have h2x : ((2 : Polynomial ℂ) * X).natDegree ≤ 1 := by compute_degree!
      calc (2 * X * Q₁ * derivative Q₂).natDegree
          ≤ (2 * X * Q₁).natDegree + (derivative Q₂).natDegree := natDegree_mul_le
        _ ≤ (2 * X).natDegree + Q₁.natDegree + (derivative Q₂).natDegree := by
            have := natDegree_mul_le (p := (2 : Polynomial ℂ) * X) (q := Q₁); omega
        _ ≤ 1 + Q₁.natDegree + (Q₂.natDegree - 1) := by omega
        _ = Q₀.natDegree := by omega
  have hR_deg : R.natDegree ≤ Q₀.natDegree := by
    have hH_deg : H.natDegree ≤ Q₀.natDegree :=
      (natDegree_add_le _ _).trans (max_le h1_deg h2_deg)
    exact (natDegree_add_le _ _).trans (max_le hH_deg le_rfl)
  -- Coefficient of R at Q₀.natDegree
  have hQ_lc : Q.leadingCoeff = Q₀.leadingCoeff := by
    rw [hQ_eq, leadingCoeff_mul, leadingCoeff_X, one_mul]
  have hQ₀_lc : Q₀.leadingCoeff = Q₁.leadingCoeff * Q₂.leadingCoeff := by
    rw [hQ₀_eq, leadingCoeff_mul]
  have hc1 : (X * derivative Q₁ * Q₂).coeff Q₀.natDegree =
      (Q₁.natDegree : ℂ) * Q₀.leadingCoeff := by
    by_cases h1 : Q₁.natDegree = 0
    · have : derivative Q₁ = 0 := by rw [eq_C_of_natDegree_eq_zero h1, derivative_C]
      simp [this, h1]
    · have hX_d1 : (X * derivative Q₁).natDegree ≤ Q₁.natDegree := by
        have hd1 := natDegree_derivative_le Q₁
        calc (X * derivative Q₁).natDegree
            ≤ X.natDegree + (derivative Q₁).natDegree := natDegree_mul_le
          _ ≤ 1 + (Q₁.natDegree - 1) := by simp; omega
          _ = Q₁.natDegree := by omega
      rw [hd_eq, coeff_mul_of_natDegree_le hX_d1 le_rfl]
      have hXd1_coeff : (X * derivative Q₁).coeff Q₁.natDegree =
          (Q₁.natDegree : ℂ) * Q₁.leadingCoeff := by
        rcases hn : Q₁.natDegree with _ | n
        · exact absurd hn h1
        · rw [coeff_X_mul, coeff_derivative, ← hn, coeff_natDegree, hn]
          push_cast
          ring
      rw [hXd1_coeff, coeff_natDegree, hQ₀_lc]
      ring
  have hc2 : (2 * X * Q₁ * derivative Q₂).coeff Q₀.natDegree =
      2 * (Q₂.natDegree : ℂ) * Q₀.leadingCoeff := by
    by_cases h2 : Q₂.natDegree = 0
    · have : derivative Q₂ = 0 := by rw [eq_C_of_natDegree_eq_zero h2, derivative_C]
      simp [this, h2]
    · have hrew : (2 : Polynomial ℂ) * X * Q₁ * derivative Q₂ =
          C 2 * (Q₁ * (X * derivative Q₂)) := by
        rw [show (2 : Polynomial ℂ) = C 2 from rfl]; ring
      rw [hrew, coeff_C_mul]
      have hX_d2 : (X * derivative Q₂).natDegree ≤ Q₂.natDegree := by
        have hd2 := natDegree_derivative_le Q₂
        calc (X * derivative Q₂).natDegree
            ≤ X.natDegree + (derivative Q₂).natDegree := natDegree_mul_le
          _ ≤ 1 + (Q₂.natDegree - 1) := by simp; omega
          _ = Q₂.natDegree := by omega
      rw [hd_eq, coeff_mul_of_natDegree_le le_rfl hX_d2]
      have hXd2_coeff : (X * derivative Q₂).coeff Q₂.natDegree =
          (Q₂.natDegree : ℂ) * Q₂.leadingCoeff := by
        rcases hn : Q₂.natDegree with _ | n
        · exact absurd hn h2
        · rw [coeff_X_mul, coeff_derivative, ← hn, coeff_natDegree, hn]
          push_cast
          ring
      rw [hXd2_coeff, coeff_natDegree, hQ₀_lc]
      ring
  have hR_coeff : R.coeff Q₀.natDegree =
      ((1 + Q₁.natDegree + 2 * Q₂.natDegree : ℕ) : ℂ) * Q.leadingCoeff := by
    simp only [R, H, coeff_add, hc1, hc2, coeff_natDegree, hQ_lc]
    push_cast
    ring
  exact ⟨Q₀, Q₁, Q₂, T, R, hQ_eq, hQ₀_eq, hQ₀_ne, hQ₁_ne, hQ₂_ne, hP_eq_TR, hR_deg, hR_coeff⟩

/-- If `bessel0L3Poly (T * Q + R) Q = 0` with `R.natDegree < Q.natDegree`, then `T.natDegree = 0`. -/
private lemma T_natDegree_eq_zero (T Q R : Polynomial ℂ) (hQ : Q ≠ 0)
    (hRQ : R.natDegree < Q.natDegree) (heq : bessel0L3Poly (T * Q + R) Q = 0) :
    T.natDegree = 0 := by
  by_contra! hT0
  have ht1 : 1 ≤ T.natDegree := Nat.pos_of_ne_zero hT0
  have hT_ne : T ≠ 0 := fun h => hT0 (by simp [h])
  set P := T * Q + R
  set t := T.natDegree
  set q := Q.natDegree
  have hTQ_deg : (T * Q).natDegree = t + q := natDegree_mul hT_ne hQ
  have hR_lt_TQ : R.natDegree < (T * Q).natDegree := by omega
  have hP_deg : P.natDegree = t + q := by
    rw [natDegree_add_eq_left_of_natDegree_lt hR_lt_TQ, hTQ_deg]
  have hP_ne : P ≠ 0 := fun h => by
    have : P.natDegree = 0 := by simp [h]
    omega
  set N := 3 * t + 3 * q + 3
  have hc := congr_arg (fun p : Polynomial ℂ => p.coeff N) heq
  dsimp only at hc
  unfold bessel0L3Poly l3PolyNum at hc
  have hsplit : X ^ 3 * (derivative (derivative P) * Q ^ 2 - 2 * derivative P * derivative Q * Q -
        P * derivative (derivative Q) * Q + 2 * P * (derivative Q) ^ 2 +
        3 * P * derivative P * Q - 3 * P ^ 2 * derivative Q + P ^ 3) +
      (4 * X ^ 3 + X) * P * Q ^ 2 - Q ^ 3 =
      X ^ 3 * P ^ 3 +
        (X ^ 3 * (derivative (derivative P) * Q ^ 2 - P * Q * derivative (derivative Q) -
          2 * derivative P * Q * derivative Q + 2 * P * (derivative Q) ^ 2 +
          3 * P * derivative P * Q - 3 * P ^ 2 * derivative Q) +
        (4 * X ^ 3 + X) * P * Q ^ 2 - Q ^ 3) := by ring
  rw [hsplit, coeff_add, coeff_zero] at hc
  -- Show the leading term X^3 * P^3 has coeff N = P.leadingCoeff ^ 3 ≠ 0
  have hlead_deg : (X ^ 3 * P ^ 3).natDegree = N := by
    rw [natDegree_mul (pow_ne_zero 3 X_ne_zero) (pow_ne_zero 3 hP_ne),
        natDegree_X_pow, natDegree_pow, hP_deg]
    omega
  have hlead_coeff : (X ^ 3 * P ^ 3).coeff N = P.leadingCoeff ^ 3 := by
    rw [← hlead_deg, coeff_natDegree, leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_X,
        one_pow, one_mul, leadingCoeff_pow]
  -- Show every other term has natDegree < N
  have hP'_deg : (derivative P).natDegree ≤ t + q - 1 := by
    have := natDegree_derivative_le P; omega
  have hP''_deg : (derivative (derivative P)).natDegree ≤ t + q - 1 := by
    have := natDegree_derivative_le (derivative P); omega
  have hQ'_deg : (derivative Q).natDegree ≤ q - 1 := by
    have := natDegree_derivative_le Q; omega
  have hQ''_deg : (derivative (derivative Q)).natDegree ≤ q - 1 := by
    have := natDegree_derivative_le (derivative Q); omega
  have hQ2_deg : (Q ^ 2).natDegree ≤ 2 * q := by
    calc (Q ^ 2).natDegree ≤ 2 * Q.natDegree := natDegree_pow_le
      _ = 2 * q := rfl
  have hQ3_deg : (Q ^ 3).natDegree ≤ 3 * q := by
    calc (Q ^ 3).natDegree ≤ 3 * Q.natDegree := natDegree_pow_le
      _ = 3 * q := rfl
  have hP2_deg : (P ^ 2).natDegree ≤ 2 * (t + q) := by
    calc (P ^ 2).natDegree ≤ 2 * P.natDegree := natDegree_pow_le
      _ = 2 * (t + q) := by rw [hP_deg]
  have h1 : (derivative (derivative P) * Q ^ 2).natDegree < 3 * t + 3 * q := by
    calc (derivative (derivative P) * Q ^ 2).natDegree
        ≤ (derivative (derivative P)).natDegree + (Q ^ 2).natDegree := natDegree_mul_le
      _ ≤ (t + q - 1) + 2 * q := by omega
      _ < 3 * t + 3 * q := by omega
  have h2 : (P * Q * derivative (derivative Q)).natDegree < 3 * t + 3 * q := by
    calc (P * Q * derivative (derivative Q)).natDegree
        ≤ (P * Q).natDegree + (derivative (derivative Q)).natDegree := natDegree_mul_le
      _ ≤ P.natDegree + Q.natDegree + (derivative (derivative Q)).natDegree := by
          have := natDegree_mul_le (p := P) (q := Q); omega
      _ ≤ (t + q) + q + (q - 1) := by omega
      _ < 3 * t + 3 * q := by omega
  have h3 : (2 * derivative P * Q * derivative Q).natDegree < 3 * t + 3 * q := by
    have h2p : ((2 : Polynomial ℂ) * derivative P).natDegree ≤ t + q - 1 := by
      grw [natDegree_mul_le]; simp; omega
    calc (2 * derivative P * Q * derivative Q).natDegree
        ≤ (2 * derivative P * Q).natDegree + (derivative Q).natDegree := natDegree_mul_le
      _ ≤ (2 * derivative P).natDegree + Q.natDegree + (derivative Q).natDegree := by
          have := natDegree_mul_le (p := (2 : Polynomial ℂ) * derivative P) (q := Q); omega
      _ ≤ (t + q - 1) + q + (q - 1) := by omega
      _ < 3 * t + 3 * q := by omega
  have h4 : (2 * P * (derivative Q) ^ 2).natDegree < 3 * t + 3 * q := by
    have h2p : ((2 : Polynomial ℂ) * P).natDegree ≤ t + q := by
      grw [natDegree_mul_le]; simp [hP_deg]
    have hq'2 : ((derivative Q) ^ 2).natDegree ≤ 2 * (q - 1) := by
      calc ((derivative Q) ^ 2).natDegree ≤ 2 * (derivative Q).natDegree := natDegree_pow_le
        _ ≤ 2 * (q - 1) := by omega
    calc (2 * P * (derivative Q) ^ 2).natDegree
        ≤ (2 * P).natDegree + ((derivative Q) ^ 2).natDegree := natDegree_mul_le
      _ ≤ (t + q) + 2 * (q - 1) := by omega
      _ < 3 * t + 3 * q := by omega
  have h5 : (3 * P * derivative P * Q).natDegree < 3 * t + 3 * q := by
    have h3p : ((3 : Polynomial ℂ) * P).natDegree ≤ t + q := by
      grw [natDegree_mul_le]; simp [hP_deg]
    calc (3 * P * derivative P * Q).natDegree
        ≤ (3 * P * derivative P).natDegree + Q.natDegree := natDegree_mul_le
      _ ≤ (3 * P).natDegree + (derivative P).natDegree + Q.natDegree := by
          have := natDegree_mul_le (p := (3 : Polynomial ℂ) * P) (q := derivative P); omega
      _ ≤ (t + q) + (t + q - 1) + q := by omega
      _ < 3 * t + 3 * q := by omega
  have h6 : (3 * P ^ 2 * derivative Q).natDegree < 3 * t + 3 * q := by
    have h3p2 : ((3 : Polynomial ℂ) * P ^ 2).natDegree ≤ 2 * (t + q) := by
      grw [natDegree_mul_le]; simp; omega
    calc (3 * P ^ 2 * derivative Q).natDegree
        ≤ (3 * P ^ 2).natDegree + (derivative Q).natDegree := natDegree_mul_le
      _ ≤ 2 * (t + q) + (q - 1) := by omega
      _ < 3 * t + 3 * q := by omega
  have hinner : (derivative (derivative P) * Q ^ 2 - P * Q * derivative (derivative Q) -
        2 * derivative P * Q * derivative Q + 2 * P * (derivative Q) ^ 2 +
        3 * P * derivative P * Q - 3 * P ^ 2 * derivative Q).natDegree < 3 * t + 3 * q := by
    have ha := (natDegree_sub_le _ _).trans_lt (max_lt h1 h2)
    have hb := (natDegree_sub_le _ _).trans_lt (max_lt ha h3)
    have hd := (natDegree_add_le _ _).trans_lt (max_lt hb h4)
    have he := (natDegree_add_le _ _).trans_lt (max_lt hd h5)
    exact (natDegree_sub_le _ _).trans_lt (max_lt he h6)
  have hX3inner : (X ^ 3 * (derivative (derivative P) * Q ^ 2 - P * Q * derivative (derivative Q) -
        2 * derivative P * Q * derivative Q + 2 * P * (derivative Q) ^ 2 +
        3 * P * derivative P * Q - 3 * P ^ 2 * derivative Q)).natDegree < N := by
    calc _ ≤ (X ^ 3 : Polynomial ℂ).natDegree + _ := natDegree_mul_le
      _ < 3 + (3 * t + 3 * q) := by rw [natDegree_X_pow]; omega
      _ = N := by omega
  have h4x3 : ((4 * X ^ 3 + X : Polynomial ℂ) * P * Q ^ 2).natDegree < N := by
    have h4x : (4 * X ^ 3 + X : Polynomial ℂ).natDegree ≤ 3 := by compute_degree!
    calc ((4 * X ^ 3 + X) * P * Q ^ 2).natDegree
        ≤ ((4 * X ^ 3 + X) * P).natDegree + (Q ^ 2).natDegree := natDegree_mul_le
      _ ≤ (4 * X ^ 3 + X).natDegree + P.natDegree + (Q ^ 2).natDegree := by
          have := natDegree_mul_le (p := (4 * X ^ 3 + X : Polynomial ℂ)) (q := P); omega
      _ ≤ 3 + (t + q) + 2 * q := by omega
      _ < N := by omega
  have hrest_deg : (X ^ 3 * (derivative (derivative P) * Q ^ 2 - P * Q * derivative (derivative Q) -
        2 * derivative P * Q * derivative Q + 2 * P * (derivative Q) ^ 2 +
        3 * P * derivative P * Q - 3 * P ^ 2 * derivative Q) +
      (4 * X ^ 3 + X) * P * Q ^ 2 - Q ^ 3).natDegree < N := by
    have ha := (natDegree_add_le _ _).trans_lt (max_lt hX3inner h4x3)
    exact (natDegree_sub_le _ _).trans_lt (max_lt ha (by omega))
  rw [hlead_coeff, coeff_eq_zero_of_natDegree_lt hrest_deg, add_zero] at hc
  exact pow_ne_zero 3 (leadingCoeff_ne_zero.mpr hP_ne) hc

/-- Degree bound for the nonlinear tail `l3PolyNum R Q` when `R.natDegree < Q.natDegree`. -/
private lemma natDegree_l3PolyNum_lt (R Q : Polynomial ℂ) (q : ℕ)
    (hQ_deg : Q.natDegree = q) (hq1 : 1 ≤ q) (hR_deg : R.natDegree ≤ q - 1) :
    (l3PolyNum R Q).natDegree ≤ 3 * q - 2 := by
  unfold l3PolyNum
  have hQ'_deg : (derivative Q).natDegree ≤ q - 1 := by
    have := natDegree_derivative_le Q; omega
  have hQ2_deg : (Q ^ 2).natDegree ≤ 2 * q := by
    calc (Q ^ 2).natDegree ≤ 2 * Q.natDegree := natDegree_pow_le
      _ = 2 * q := by rw [hQ_deg]
  have hR2_deg : (R ^ 2).natDegree ≤ 2 * (q - 1) := by
    calc (R ^ 2).natDegree ≤ 2 * R.natDegree := natDegree_pow_le
      _ ≤ 2 * (q - 1) := by omega
  have h1 : (derivative (derivative R) * Q ^ 2).natDegree ≤ 3 * q - 2 := by
    by_cases hr : R.natDegree ≤ 1
    · have : derivative (derivative R) = 0 := by
        have hd1 : (derivative R).natDegree = 0 := by
          have := natDegree_derivative_le R; omega
        rw [eq_C_of_natDegree_eq_zero hd1, derivative_C]
      simp [this]
    · have hd2 : (derivative (derivative R)).natDegree ≤ q - 3 := by
        have h1' := natDegree_derivative_le R
        have h2' := natDegree_derivative_le (derivative R)
        omega
      calc (derivative (derivative R) * Q ^ 2).natDegree
          ≤ (derivative (derivative R)).natDegree + (Q ^ 2).natDegree := natDegree_mul_le
        _ ≤ (q - 3) + 2 * q := by omega
        _ ≤ 3 * q - 2 := by omega
  have h2 : (R * Q * derivative (derivative Q)).natDegree ≤ 3 * q - 2 := by
    by_cases hq2 : q ≤ 1
    · have : derivative (derivative Q) = 0 := by
        have hd1 : (derivative Q).natDegree = 0 := by
          have := natDegree_derivative_le Q; omega
        rw [eq_C_of_natDegree_eq_zero hd1, derivative_C]
      simp [this]
    · have hd2 : (derivative (derivative Q)).natDegree ≤ q - 2 := by
        have h1' := natDegree_derivative_le Q
        have h2' := natDegree_derivative_le (derivative Q)
        omega
      calc (R * Q * derivative (derivative Q)).natDegree
          ≤ (R * Q).natDegree + (derivative (derivative Q)).natDegree := natDegree_mul_le
        _ ≤ R.natDegree + Q.natDegree + (derivative (derivative Q)).natDegree := by
            have := natDegree_mul_le (p := R) (q := Q); omega
        _ ≤ (q - 1) + q + (q - 2) := by omega
        _ ≤ 3 * q - 2 := by omega
  have h3 : (2 * derivative R * Q * derivative Q).natDegree ≤ 3 * q - 2 := by
    by_cases hr0 : R.natDegree = 0
    · have : derivative R = 0 := by rw [eq_C_of_natDegree_eq_zero hr0, derivative_C]
      simp [this]
    · have hd1 : (derivative R).natDegree ≤ q - 2 := by
        have := natDegree_derivative_le R; omega
      have h2r : ((2 : Polynomial ℂ) * derivative R).natDegree ≤ q - 2 := by
        grw [natDegree_mul_le]; simp; omega
      calc (2 * derivative R * Q * derivative Q).natDegree
          ≤ (2 * derivative R * Q).natDegree + (derivative Q).natDegree := natDegree_mul_le
        _ ≤ (2 * derivative R).natDegree + Q.natDegree + (derivative Q).natDegree := by
            have := natDegree_mul_le (p := (2 : Polynomial ℂ) * derivative R) (q := Q); omega
        _ ≤ (q - 2) + q + (q - 1) := by omega
        _ ≤ 3 * q - 2 := by omega
  have h4 : (2 * R * (derivative Q) ^ 2).natDegree ≤ 3 * q - 2 := by
    have h2r : ((2 : Polynomial ℂ) * R).natDegree ≤ q - 1 := by
      grw [natDegree_mul_le]; simp; omega
    have hq'2 : ((derivative Q) ^ 2).natDegree ≤ 2 * (q - 1) := by
      calc ((derivative Q) ^ 2).natDegree ≤ 2 * (derivative Q).natDegree := natDegree_pow_le
        _ ≤ 2 * (q - 1) := by omega
    calc (2 * R * (derivative Q) ^ 2).natDegree
        ≤ (2 * R).natDegree + ((derivative Q) ^ 2).natDegree := natDegree_mul_le
      _ ≤ (q - 1) + 2 * (q - 1) := by omega
      _ ≤ 3 * q - 2 := by omega
  have h5 : (3 * R * derivative R * Q).natDegree ≤ 3 * q - 2 := by
    by_cases hr0 : R.natDegree = 0
    · have : derivative R = 0 := by rw [eq_C_of_natDegree_eq_zero hr0, derivative_C]
      simp [this]
    · have hd1 : (derivative R).natDegree ≤ q - 2 := by
        have := natDegree_derivative_le R; omega
      have h3r : ((3 : Polynomial ℂ) * R).natDegree ≤ q - 1 := by
        grw [natDegree_mul_le]; simp; omega
      calc (3 * R * derivative R * Q).natDegree
          ≤ (3 * R * derivative R).natDegree + Q.natDegree := natDegree_mul_le
        _ ≤ (3 * R).natDegree + (derivative R).natDegree + Q.natDegree := by
            have := natDegree_mul_le (p := (3 : Polynomial ℂ) * R) (q := derivative R); omega
        _ ≤ (q - 1) + (q - 2) + q := by omega
        _ ≤ 3 * q - 2 := by omega
  have h6 : (3 * R ^ 2 * derivative Q).natDegree ≤ 3 * q - 2 := by
    have h3r2 : ((3 : Polynomial ℂ) * R ^ 2).natDegree ≤ 2 * (q - 1) := by
      grw [natDegree_mul_le]; simp; omega
    calc (3 * R ^ 2 * derivative Q).natDegree
        ≤ (3 * R ^ 2).natDegree + (derivative Q).natDegree := natDegree_mul_le
      _ ≤ 2 * (q - 1) + (q - 1) := by omega
      _ ≤ 3 * q - 2 := by omega
  have h7 : (R ^ 3).natDegree ≤ 3 * q - 2 := by
    calc (R ^ 3).natDegree ≤ 3 * R.natDegree := natDegree_pow_le
      _ ≤ 3 * (q - 1) := by omega
      _ ≤ 3 * q - 2 := by omega
  have h2' : (2 * derivative R * derivative Q * Q).natDegree ≤ 3 * q - 2 := by
    have : 2 * derivative R * derivative Q * Q = 2 * derivative R * Q * derivative Q := by ring
    rwa [this]
  have h3' : (R * derivative (derivative Q) * Q).natDegree ≤ 3 * q - 2 := by
    have : R * derivative (derivative Q) * Q = R * Q * derivative (derivative Q) := by ring
    rwa [this]
  have ha := (natDegree_sub_le _ _).trans (max_le h1 h2')
  have hb := (natDegree_sub_le _ _).trans (max_le ha h3')
  have hc := (natDegree_add_le _ _).trans (max_le hb h4)
  have hd := (natDegree_add_le _ _).trans (max_le hc h5)
  have he := (natDegree_sub_le _ _).trans (max_le hd h6)
  exact (natDegree_add_le _ _).trans (max_le he h7)

/-- Contradiction at `∞` when `P = C a * Q + R` and `R.coeff (Q.natDegree - 1) = B * Q.lc` with `B ≠ 0`. -/
private lemma const_T_contradiction (a B : ℂ) (Q R : Polynomial ℂ) (d : ℕ)
    (hQ_ne : Q ≠ 0) (hQ_deg : Q.natDegree = d + 1)
    (hR_deg : R.natDegree ≤ d) (hR_coeff : R.coeff d = B * Q.leadingCoeff)
    (hB_ne : B ≠ 0) (heq : bessel0L3Poly (C a * Q + R) Q = 0) :
    False := by
  set q := d + 1
  -- Rewrite bessel0L3Poly (C a * Q + R) Q into leading + subleading + lower-order tail
  set tail : Polynomial ℂ :=
    X ^ 3 * (C (3 * a) * (derivative R * Q - R * derivative Q) * Q +
      C (3 * a) * R ^ 2 * Q + l3PolyNum R Q) +
    X * (C a * Q + R) * Q ^ 2 - Q ^ 3
  have hexpand : bessel0L3Poly (C a * Q + R) Q =
      C (a ^ 3 + 4 * a) * (X ^ 3 * Q ^ 3) +
      C (3 * a ^ 2 + 4) * (X ^ 3 * (R * Q ^ 2)) + tail := by
    simp only [tail]
    unfold bessel0L3Poly l3PolyNum
    simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add]
    have hC1 : C (a ^ 3 + 4 * a) = C a ^ 3 + 4 * C a := by
      rw [map_add, map_pow, map_mul, show C (4 : ℂ) = 4 from rfl]
    have hC2 : C (3 * a ^ 2 + 4) = 3 * C a ^ 2 + 4 := by
      rw [map_add, map_mul, map_pow, show C (3 : ℂ) = 3 from rfl, show C (4 : ℂ) = 4 from rfl]
    have hC3 : C (3 * a) = 3 * C a := by
      rw [map_mul, show C (3 : ℂ) = 3 from rfl]
    rw [hC1, hC2, hC3]
    ring
  rw [hexpand] at heq
  -- Bound natDegree of tail ≤ 3 * q + 1
  have hQ'_deg : (derivative Q).natDegree ≤ d := by
    have := natDegree_derivative_le Q; omega
  have hQ2_deg : (Q ^ 2).natDegree ≤ 2 * q := by
    calc (Q ^ 2).natDegree ≤ 2 * Q.natDegree := natDegree_pow_le
      _ = 2 * q := by rw [hQ_deg]
  have hQ3_deg : (Q ^ 3).natDegree ≤ 3 * q := by
    calc (Q ^ 3).natDegree ≤ 3 * Q.natDegree := natDegree_pow_le
      _ = 3 * q := by rw [hQ_deg]
  have ht1 : (C (3 * a) * (derivative R * Q - R * derivative Q) * Q).natDegree ≤ 3 * q - 2 := by
    have hdRQ : (derivative R * Q).natDegree ≤ 2 * q - 2 := by
      by_cases hr0 : R.natDegree = 0
      · have : derivative R = 0 := by rw [eq_C_of_natDegree_eq_zero hr0, derivative_C]
        simp [this]
      · have hd1 : (derivative R).natDegree ≤ d - 1 := by
          have := natDegree_derivative_le R; omega
        calc (derivative R * Q).natDegree
            ≤ (derivative R).natDegree + Q.natDegree := natDegree_mul_le
          _ ≤ (d - 1) + (d + 1) := by omega
          _ = 2 * q - 2 := by omega
    have hRdQ : (R * derivative Q).natDegree ≤ 2 * q - 2 := by
      calc (R * derivative Q).natDegree
          ≤ R.natDegree + (derivative Q).natDegree := natDegree_mul_le
        _ ≤ d + d := by omega
        _ = 2 * q - 2 := by omega
    have hdiff : (derivative R * Q - R * derivative Q).natDegree ≤ 2 * q - 2 :=
      (natDegree_sub_le _ _).trans (max_le hdRQ hRdQ)
    calc (C (3 * a) * (derivative R * Q - R * derivative Q) * Q).natDegree
        ≤ (C (3 * a) * (derivative R * Q - R * derivative Q)).natDegree + Q.natDegree :=
          natDegree_mul_le
      _ ≤ (C (3 * a)).natDegree + (derivative R * Q - R * derivative Q).natDegree + Q.natDegree := by
          have := natDegree_mul_le (p := C (3 * a)) (q := derivative R * Q - R * derivative Q)
          omega
      _ ≤ 0 + (2 * q - 2) + q := by rw [natDegree_C]; omega
      _ = 3 * q - 2 := by omega
  have ht2 : (C (3 * a) * R ^ 2 * Q).natDegree ≤ 3 * q - 2 := by
    have hR2 : (R ^ 2).natDegree ≤ 2 * d := by
      calc (R ^ 2).natDegree ≤ 2 * R.natDegree := natDegree_pow_le
        _ ≤ 2 * d := by omega
    calc (C (3 * a) * R ^ 2 * Q).natDegree
        ≤ (C (3 * a) * R ^ 2).natDegree + Q.natDegree := natDegree_mul_le
      _ ≤ (C (3 * a)).natDegree + (R ^ 2).natDegree + Q.natDegree := by
          have := natDegree_mul_le (p := C (3 * a)) (q := R ^ 2); omega
      _ ≤ 0 + 2 * d + (d + 1) := by rw [natDegree_C]; omega
      _ = 3 * q - 2 := by omega
  have ht3 : (l3PolyNum R Q).natDegree ≤ 3 * q - 2 :=
    natDegree_l3PolyNum_lt R Q q hQ_deg (by omega) (by omega)
  have hX3t : (X ^ 3 * (C (3 * a) * (derivative R * Q - R * derivative Q) * Q +
      C (3 * a) * R ^ 2 * Q + l3PolyNum R Q)).natDegree ≤ 3 * q + 1 := by
    have hsum : (C (3 * a) * (derivative R * Q - R * derivative Q) * Q +
        C (3 * a) * R ^ 2 * Q + l3PolyNum R Q).natDegree ≤ 3 * q - 2 :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ht1 ht2)) ht3)
    calc _ ≤ (X ^ 3 : Polynomial ℂ).natDegree + _ := natDegree_mul_le
      _ ≤ 3 + (3 * q - 2) := by rw [natDegree_X_pow]; omega
      _ = 3 * q + 1 := by omega
  have hXt : (X * (C a * Q + R) * Q ^ 2).natDegree ≤ 3 * q + 1 := by
    have hCaQ : (C a * Q).natDegree ≤ q := by
      calc (C a * Q).natDegree ≤ (C a).natDegree + Q.natDegree := natDegree_mul_le
        _ = 0 + q := by rw [natDegree_C, hQ_deg]
        _ = q := by omega
    have hsum : (C a * Q + R).natDegree ≤ q :=
      (natDegree_add_le _ _).trans (max_le hCaQ (by omega))
    calc (X * (C a * Q + R) * Q ^ 2).natDegree
        ≤ (X * (C a * Q + R)).natDegree + (Q ^ 2).natDegree := natDegree_mul_le
      _ ≤ X.natDegree + (C a * Q + R).natDegree + (Q ^ 2).natDegree := by
          have := natDegree_mul_le (p := X) (q := C a * Q + R); omega
      _ ≤ 1 + q + 2 * q := by simp; omega
      _ = 3 * q + 1 := by omega
  have htail_deg : tail.natDegree ≤ 3 * q + 1 :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le hX3t hXt)) (by omega))
  -- Step 1: Extract coeff at 3 * q + 3 to deduce a^3 + 4 * a = 0
  have hQl : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ_ne
  have ha_eq : a ^ 3 + 4 * a = 0 := by
    have hc := congr_arg (fun p : Polynomial ℂ => p.coeff (3 * q + 3)) heq
    simp only [coeff_zero, coeff_add, coeff_C_mul] at hc
    have h1 : (X ^ 3 * Q ^ 3).coeff (3 * q + 3) = Q.leadingCoeff ^ 3 := by
      rw [show 3 * q + 3 = 3 * q + 3 from rfl, coeff_X_pow_mul]
      have hQ3_eq : (Q ^ 3).natDegree = 3 * q := by rw [natDegree_pow, hQ_deg]
      rw [← hQ3_eq, coeff_natDegree, leadingCoeff_pow]
    have h2 : (X ^ 3 * (R * Q ^ 2)).coeff (3 * q + 3) = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      have hRQ2 : (R * Q ^ 2).natDegree ≤ 3 * q - 1 := by
        calc (R * Q ^ 2).natDegree ≤ R.natDegree + (Q ^ 2).natDegree := natDegree_mul_le
          _ ≤ d + 2 * q := by omega
          _ = 3 * q - 1 := by omega
      calc (X ^ 3 * (R * Q ^ 2)).natDegree
          ≤ (X ^ 3 : Polynomial ℂ).natDegree + (R * Q ^ 2).natDegree := natDegree_mul_le
        _ ≤ 3 + (3 * q - 1) := by rw [natDegree_X_pow]; omega
        _ < 3 * q + 3 := by omega
    have h3 : tail.coeff (3 * q + 3) = 0 :=
      coeff_eq_zero_of_natDegree_le_lt htail_deg (by omega)
    rw [h1, h2, h3, mul_zero, add_zero, add_zero] at hc
    exact (mul_eq_zero.mp hc).resolve_right (pow_ne_zero 3 hQl)
  -- Step 2: Substitute a^3 + 4 * a = 0 and extract coeff at 3 * q + 2
  rw [ha_eq, map_zero, zero_mul, zero_add] at heq
  have hc2 := congr_arg (fun p : Polynomial ℂ => p.coeff (3 * q + 2)) heq
  simp only [coeff_zero, coeff_add, coeff_C_mul] at hc2
  have hRQ2_coeff : (X ^ 3 * (R * Q ^ 2)).coeff (3 * q + 2) = B * Q.leadingCoeff ^ 3 := by
    rw [show 3 * q + 2 = (3 * q - 1) + 3 by omega, coeff_X_pow_mul,
        show 3 * q - 1 = d + 2 * q by omega]
    rw [coeff_mul_of_natDegree_le hR_deg hQ2_deg, hR_coeff]
    have hQ2_eq : (Q ^ 2).natDegree = 2 * q := by rw [natDegree_pow, hQ_deg]
    rw [← hQ2_eq, coeff_natDegree, leadingCoeff_pow]
    ring
  have htail2 : tail.coeff (3 * q + 2) = 0 :=
    coeff_eq_zero_of_natDegree_le_lt htail_deg (by omega)
  rw [hRQ2_coeff, htail2, add_zero] at hc2
  -- Step 3: Show 3 * a^2 + 4 ≠ 0 from a^3 + 4 * a = 0
  have h3a2_ne : 3 * a ^ 2 + 4 ≠ 0 := by
    have hfac : a * (a ^ 2 + 4) = 0 := by linear_combination ha_eq
    rcases mul_eq_zero.mp hfac with ha0 | ha2
    · rw [ha0]; norm_num
    · intro h0
      have : (8 : ℂ) = 0 := by linear_combination 3 * ha2 - h0
      norm_num at this
  exact mul_ne_zero h3a2_ne (mul_ne_zero hB_ne (pow_ne_zero 3 hQl)) hc2

/-- **Theorem 5, Kovacic Case 2 (`bessel0Potential`):**
    There is no rational solution `θ = P / Q ∈ ℂ(x)` to
    `kovacicL3LogDeriv bessel0Potential θ = 0` on `ℂ \ ({0} ∪ Z(Q))`. -/
theorem theorem5_case2_full :
    ¬ ∃ (P Q : Polynomial ℂ), Q ≠ 0 ∧
      ∀ x : ℂ, x ≠ 0 → Q.eval x ≠ 0 →
        kovacicL3LogDeriv bessel0Potential (fun w => P.eval w / Q.eval w) x = 0 := by
  rintro ⟨P, Q, hQ, hl3⟩
  obtain ⟨P₁, Q₁, hQ₁_ne, hcop, heq⟩ := coprime_l3_poly_reduction P Q hQ hl3
  obtain ⟨Q₀, A, B, T, R, hQ₁_eq, _, hQ₀_ne, _, _, hP₁_eq, hR_deg, hR_coeff⟩ :=
    factor_Q_and_P P₁ Q₁ hQ₁_ne hcop heq
  have hQ₁_deg : Q₁.natDegree = Q₀.natDegree + 1 := by
    rw [hQ₁_eq, natDegree_mul X_ne_zero hQ₀_ne, natDegree_X]
    omega
  rw [hP₁_eq] at heq
  have hT_deg : T.natDegree = 0 :=
    T_natDegree_eq_zero T Q₁ R hQ₁_ne (by omega) heq
  have hT_eq : T = C (T.coeff 0) := eq_C_of_natDegree_eq_zero hT_deg
  rw [hT_eq] at heq
  have hB_ne : ((1 + A.natDegree + 2 * B.natDegree : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  exact const_T_contradiction (T.coeff 0) ((1 + A.natDegree + 2 * B.natDegree : ℕ) : ℂ)
    Q₁ R Q₀.natDegree hQ₁_ne hQ₁_deg hR_deg hR_coeff hB_ne heq


end DG26.ProofT5Case2
