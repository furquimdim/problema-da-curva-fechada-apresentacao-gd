import Proof_CategoryB_Liouvillian
import Mathlib.Algebra.Ring.Aut
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.GroupTheory.Solvable

/-!
# Category B Formalization: Picard–Vessiot Differential Galois Theory, Kovacic Invariants & Non-Solvability of SL₂(ℂ) (DG-26)

This module formalizes in the Lean 4 + Mathlib v4.21.0 kernel:

1. **Wronskian constancy (`wronskian_deriv_zero`)**:
   For two solutions `w₁, w₂` of `D (D w) = r * w` in a `DifferentialRing E`,
   `wronskian D w₁ w₂ := w₁ * D.D w₂ - w₂ * D.D w₁` has zero derivative (`D.D (wronskian D w₁ w₂) = 0`).

2. **Picard–Vessiot determinant-one representation (`diffGal_det_eq_one`)**:
   Any differential automorphism `σ : DiffAut E D` fixing constants and acting on a fundamental
   pair `(w₁, w₂)` (with nonzero Wronskian) via a constant `2 × 2` matrix `((a, b), (c, d))`
   satisfies `a * d - b * c = 1` (so the differential Galois group embeds into `SL₂`).

3. **Kovacic Case 1 Galois invariant (`borel_fixes_logDeriv`)**:
   If `σ : DiffAut E D` scales an eigenvector `w₁ ≠ 0` by a nonzero constant `c`,
   then `σ` fixes the logarithmic derivative `D.D w₁ / w₁`.

4. **Kovacic Case 2 Galois invariant (`dihedral_fixes_sym2_logDeriv`)**:
   If `σ : DiffAut E D` acts on `(w₁, w₂)` either diagonally `(c w₁, c⁻¹ w₂)` or
   anti-diagonally `(c w₂, -c⁻¹ w₁)` with `c ≠ 0`, then `σ` fixes both
   `y ^ 2` and `D.D y / y` where `y := w₁ * w₂`.

5. **Kovacic Case 3 Galois invariant (`finite_galois_implies_algebraic`)**:
   If a finite group `G` acts by ring automorphisms on `E`, then for every `w : E`,
   the monic orbit polynomial `P := ∏ σ : G, (X - C (act σ w))` vanishes at `w`,
   is monic, and has all coefficients fixed by every `τ : G`.

6. **Non-solvability of `SL₂(ℂ)` (`SL2C_not_solvable`)**:
   `Matrix.SpecialLinearGroup (Fin 2) ℂ` is perfect (`commutator = ⊤`), proved via
   elementary transvections `E₁₂(t) = ⁅diag(2, 1/2), E₁₂(t/3)⁆`,
   `E₂₁(t) = ⁅diag(1/2, 2), E₂₁(t/3)⁆`, and Bruhat/Gauss decomposition into at most
   4 transvections, yielding `¬ IsSolvable (Matrix.SpecialLinearGroup (Fin 2) ℂ)`.
-/

namespace DG26.ProofCategoryBPicardVessiot

open DG26.ProofCategoryBLiouvillian Polynomial Matrix

-- ============================================================================
-- BLOCK 1: Wronskian Constancy & Differential Automorphisms (SL₂ Embedding)
-- ============================================================================

/-- The Wronskian `w₁ * D(w₂) - w₂ * D(w₁)` in a differential ring `E`. -/
def wronskian {E : Type*} [CommRing E] (D : DifferentialRing E) (w₁ w₂ : E) : E :=
  w₁ * D.D w₂ - w₂ * D.D w₁

/-- **Theorem 1 (`wronskian_deriv_zero`)**:
    If `w₁, w₂` both satisfy the reduced second-order linear differential equation
    `D (D w) = r * w`, then their Wronskian is a differential constant: `D (W(w₁, w₂)) = 0`. -/
theorem wronskian_deriv_zero {E : Type*} [CommRing E] (D : DifferentialRing E)
    {r w₁ w₂ : E} (h₁ : D.D (D.D w₁) = r * w₁) (h₂ : D.D (D.D w₂) = r * w₂) :
    D.D (wronskian D w₁ w₂) = 0 := by
  unfold wronskian
  rw [D.map_sub, D.map_mul, D.map_mul, h₁, h₂]
  ring

/-- A differential automorphism of a differential ring `(E, D)`:
    a ring automorphism `toRingEquiv : E ≃+* E` commuting with `D.D`. -/
structure DiffAut (E : Type*) [CommRing E] (D : DifferentialRing E) where
  toRingEquiv : E ≃+* E
  map_D : ∀ x : E, toRingEquiv (D.D x) = D.D (toRingEquiv x)

namespace DiffAut

variable {E : Type*} [CommRing E] {D : DifferentialRing E}

instance : CoeFun (DiffAut E D) (fun _ => E → E) where
  coe σ := σ.toRingEquiv

@[simp] lemma map_add (σ : DiffAut E D) (x y : E) : σ (x + y) = σ x + σ y :=
  σ.toRingEquiv.map_add x y

@[simp] lemma map_sub (σ : DiffAut E D) (x y : E) : σ (x - y) = σ x - σ y :=
  σ.toRingEquiv.map_sub x y

@[simp] lemma map_mul (σ : DiffAut E D) (x y : E) : σ (x * y) = σ x * σ y :=
  σ.toRingEquiv.map_mul x y

@[simp] lemma map_neg (σ : DiffAut E D) (x : E) : σ (-x) = -σ x :=
  σ.toRingEquiv.map_neg x

@[simp] lemma map_pow (σ : DiffAut E D) (x : E) (n : ℕ) : σ (x ^ n) = (σ x) ^ n :=
  σ.toRingEquiv.map_pow x n

@[simp] lemma map_deriv (σ : DiffAut E D) (x : E) : σ (D.D x) = D.D (σ x) :=
  σ.map_D x

lemma map_div {F : Type*} [Field F] {DF : DifferentialRing F} (σ : DiffAut F DF) (x y : F) :
    σ (x / y) = σ x / σ y :=
  map_div₀ σ.toRingEquiv x y

end DiffAut

/-- Transformation law of the Wronskian under a differential automorphism acting linearly
    with constant coefficients `(a, b; c, d)` on `(w₁, w₂)`. -/
lemma wronskian_transform {E : Type*} [CommRing E] (D : DifferentialRing E)
    (σ : DiffAut E D) {w₁ w₂ a b c d : E}
    (ha : D.D a = 0) (hb : D.D b = 0) (hc : D.D c = 0) (hd : D.D d = 0)
    (hσ₁ : σ w₁ = a * w₁ + b * w₂) (hσ₂ : σ w₂ = c * w₁ + d * w₂) :
    σ (wronskian D w₁ w₂) = (a * d - b * c) * wronskian D w₁ w₂ := by
  unfold wronskian
  rw [σ.map_sub, σ.map_mul, σ.map_mul, σ.map_deriv, σ.map_deriv, hσ₁, hσ₂]
  rw [D.map_add, D.map_mul, D.map_mul, D.map_add, D.map_mul, D.map_mul, ha, hb, hc, hd]
  ring

/-- **Theorem 2 (`diffGal_det_eq_one`)**:
    If `w₁, w₂` satisfy `D (D wᵢ) = r * wᵢ` in an integral domain `E` (in particular, any field)
    with nonzero Wronskian `W := wronskian D w₁ w₂ ≠ 0`, and `σ : DiffAut E D` fixes differential
    constants (`∀ x, D.D x = 0 → σ x = x`) and acts on `(w₁, w₂)` via a constant matrix
    `((a, b), (c, d))`, then `a * d - b * c = 1`. -/
theorem diffGal_det_eq_one {E : Type*} [CommRing E] [IsDomain E] (D : DifferentialRing E)
    (σ : DiffAut E D) {r w₁ w₂ a b c d : E}
    (h₁ : D.D (D.D w₁) = r * w₁) (h₂ : D.D (D.D w₂) = r * w₂)
    (hconst : ∀ x : E, D.D x = 0 → σ x = x)
    (hW : wronskian D w₁ w₂ ≠ 0)
    (ha : D.D a = 0) (hb : D.D b = 0) (hc : D.D c = 0) (hd : D.D d = 0)
    (hσ₁ : σ w₁ = a * w₁ + b * w₂) (hσ₂ : σ w₂ = c * w₁ + d * w₂) :
    a * d - b * c = 1 := by
  have hDW : D.D (wronskian D w₁ w₂) = 0 := wronskian_deriv_zero D h₁ h₂
  have hfix : σ (wronskian D w₁ w₂) = wronskian D w₁ w₂ := hconst _ hDW
  have htr : σ (wronskian D w₁ w₂) = (a * d - b * c) * wronskian D w₁ w₂ :=
    wronskian_transform D σ ha hb hc hd hσ₁ hσ₂
  have hmul : (a * d - b * c - 1) * wronskian D w₁ w₂ = 0 := by
    have h1 : (a * d - b * c) * wronskian D w₁ w₂ = wronskian D w₁ w₂ := htr.symm.trans hfix
    calc (a * d - b * c - 1) * wronskian D w₁ w₂
        = (a * d - b * c) * wronskian D w₁ w₂ - wronskian D w₁ w₂ := by ring
      _ = wronskian D w₁ w₂ - wronskian D w₁ w₂ := by rw [h1]
      _ = 0 := sub_self _
  have hsub : a * d - b * c - 1 = 0 := (mul_eq_zero.mp hmul).resolve_right hW
  exact sub_eq_zero.mp hsub

-- ============================================================================
-- BLOCK 2: Kovacic Galois Invariants (Cases 1, 2, and 3)
-- ============================================================================

/-- **Theorem 3 (`borel_fixes_logDeriv`, Kovacic Case 1 Galois Invariant)**:
    In a differential field `(E, D)`, if a differential automorphism `σ` scales `w₁ ≠ 0`
    by a nonzero constant `c` (`D c = 0`, `c ≠ 0`), then `σ` fixes the logarithmic
    derivative `D w₁ / w₁`. (`_hw : w₁ ≠ 0` is kept as a semantic domain guard preventing
    degenerate `0 / 0` division in total field division.) -/
theorem borel_fixes_logDeriv {E : Type*} [Field E] (D : DifferentialRing E)
    (σ : DiffAut E D) {w₁ c : E}
    (hσ : σ w₁ = c * w₁) (hcD : D.D c = 0) (hc : c ≠ 0) (_hw : w₁ ≠ 0) :
    σ (D.D w₁ / w₁) = D.D w₁ / w₁ := by
  rw [σ.map_div, σ.map_deriv, hσ, D.map_mul, hcD, zero_mul, zero_add]
  exact mul_div_mul_left (D.D w₁) w₁ hc

/-- **Theorem 4 (`dihedral_fixes_sym2_logDeriv`, Kovacic Case 2 Galois Invariant)**:
    In a differential field `(E, D)`, if `w₁ ≠ 0`, `w₂ ≠ 0`, `y := w₁ * w₂`, and `σ : DiffAut E D`
    either scales (`σ w₁ = c * w₁ ∧ σ w₂ = c⁻¹ * w₂`) or swaps
    (`σ w₁ = c * w₂ ∧ σ w₂ = -(c⁻¹) * w₁`) with `c ≠ 0`, then `σ` fixes
    both `y ^ 2` and `D y / y`. (`_hw₁`, `_hw₂` are semantic domain guards preventing
    degenerate `0 / 0` division.) -/
theorem dihedral_fixes_sym2_logDeriv {E : Type*} [Field E] (D : DifferentialRing E)
    (σ : DiffAut E D) {w₁ w₂ c : E}
    (_hw₁ : w₁ ≠ 0) (_hw₂ : w₂ ≠ 0) (hc : c ≠ 0)
    (hσ : (σ w₁ = c * w₁ ∧ σ w₂ = c⁻¹ * w₂) ∨
          (σ w₁ = c * w₂ ∧ σ w₂ = -(c⁻¹) * w₁)) :
    σ ((w₁ * w₂) ^ 2) = (w₁ * w₂) ^ 2 ∧
      σ (D.D (w₁ * w₂) / (w₁ * w₂)) = D.D (w₁ * w₂) / (w₁ * w₂) := by
  rcases hσ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hy : σ (w₁ * w₂) = w₁ * w₂ := by
      rw [σ.map_mul, h1, h2]
      calc (c * w₁) * (c⁻¹ * w₂) = (c * c⁻¹) * (w₁ * w₂) := by ring
        _ = 1 * (w₁ * w₂) := by rw [mul_inv_cancel₀ hc]
        _ = w₁ * w₂ := one_mul _
    refine ⟨?_, ?_⟩
    · rw [σ.map_pow, hy]
    · rw [σ.map_div, σ.map_deriv, hy]
  · have hy : σ (w₁ * w₂) = -(w₁ * w₂) := by
      rw [σ.map_mul, h1, h2]
      calc (c * w₂) * (-(c⁻¹) * w₁) = -(c * c⁻¹) * (w₁ * w₂) := by ring
        _ = -1 * (w₁ * w₂) := by rw [mul_inv_cancel₀ hc]
        _ = -(w₁ * w₂) := by ring
    refine ⟨?_, ?_⟩
    · rw [σ.map_pow, hy, neg_sq]
    · rw [σ.map_div, σ.map_deriv, hy, D.map_neg, neg_div_neg_eq]

/-- **Theorem 5 (`finite_galois_implies_algebraic`, Kovacic Case 3 Galois Invariant)**:
    If a finite group `G` acts on a commutative ring `E` by ring automorphisms
    `act : G →* (E ≃+* E)`, then for every `w : E`, the orbit polynomial
    `P := ∏ σ : G, (X - C (act σ w))` satisfies:
    1. `P.eval w = 0`,
    2. `P.Monic`, and
    3. `∀ τ : G, ∀ n : ℕ, act τ (P.coeff n) = P.coeff n`. -/
theorem finite_galois_implies_algebraic {G E : Type*} [Group G] [Fintype G] [CommRing E]
    (act : G →* (E ≃+* E)) (w : E) :
    let P : Polynomial E := ∏ σ : G, (Polynomial.X - Polynomial.C (act σ w))
    P.eval w = 0 ∧ P.Monic ∧ ∀ (τ : G) (n : ℕ), act τ (P.coeff n) = P.coeff n := by
  intro P
  refine ⟨?_, ?_, ?_⟩
  · -- (1) P.eval w = 0
    change Polynomial.eval w (∏ σ : G, (Polynomial.X - Polynomial.C (act σ w))) = 0
    rw [Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (1 : G))
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, map_one]
    exact sub_self w
  · -- (2) P.Monic
    exact Polynomial.monic_prod_of_monic Finset.univ _ (fun σ _ => Polynomial.monic_X_sub_C _)
  · -- (3) Every coefficient of P is fixed by every τ : G
    intro τ n
    have hmap : P.map (act τ : E →+* E) = P := by
      change (∏ σ : G, (Polynomial.X - Polynomial.C (act σ w))).map (act τ : E →+* E) =
        ∏ σ : G, (Polynomial.X - Polynomial.C (act σ w))
      rw [Polynomial.map_prod]
      have hterm : ∀ σ : G,
          (Polynomial.X - Polynomial.C (act σ w)).map (act τ : E →+* E) =
            Polynomial.X - Polynomial.C (act (τ * σ) w) := by
        intro σ
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        congr 2
        rw [map_mul]
        rfl
      simp_rw [hterm]
      exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ (fun _ => rfl)
    calc act τ (P.coeff n)
        = (P.map (act τ : E →+* E)).coeff n := (Polynomial.coeff_map (act τ : E →+* E) n).symm
      _ = P.coeff n := by rw [hmap]

-- ============================================================================
-- BLOCK 3: Perfectness and Non-Solvability of SL₂(ℂ)
-- ============================================================================

/-- Upper-triangular elementary transvection `E₁₂(t) = !![1, t; 0, 1]` in `SL₂(ℂ)`. -/
def E12 (t : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- Lower-triangular elementary transvection `E₂₁(t) = !![1, 0; t, 1]` in `SL₂(ℂ)`. -/
def E21 (t : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩

/-- Diagonal element `diagSL(a) = !![a, 0; 0, a⁻¹]` in `SL₂(ℂ)` for `a ≠ 0`. -/
noncomputable def diagSL (a : ℂ) (ha : a ≠ 0) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![a, 0; 0, a⁻¹], by simp [Matrix.det_fin_two, mul_inv_cancel₀ ha]⟩

lemma E12_inv (t : ℂ) : (E12 t)⁻¹ = E12 (-t) := by
  apply inv_eq_of_mul_eq_one_right
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E12, Matrix.mul_apply, Fin.sum_univ_two]

lemma E21_inv (t : ℂ) : (E21 t)⁻¹ = E21 (-t) := by
  apply inv_eq_of_mul_eq_one_right
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E21, Matrix.mul_apply, Fin.sum_univ_two]

lemma diagSL_inv (a : ℂ) (ha : a ≠ 0) : (diagSL a ha)⁻¹ = diagSL a⁻¹ (inv_ne_zero ha) := by
  apply inv_eq_of_mul_eq_one_right
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagSL, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ ha, inv_mul_cancel₀ ha]

/-- Commutator realization of `E₁₂(t)`:
    `E₁₂(t) = ⁅diag(2, 1/2), E₁₂(t/3)⁆`. -/
lemma E12_eq_commutator (t : ℂ) :
    E12 t = ⁅diagSL 2 (by norm_num), E12 (t / 3)⁆ := by
  rw [commutatorElement_def, diagSL_inv, E12_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E12, diagSL, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Commutator realization of `E₂₁(t)`:
    `E₂₁(t) = ⁅diag(1/2, 2), E₂₁(t/3)⁆`. -/
lemma E21_eq_commutator (t : ℂ) :
    E21 t = ⁅diagSL (2⁻¹) (by norm_num), E21 (t / 3)⁆ := by
  rw [commutatorElement_def, diagSL_inv, E21_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E21, diagSL, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma E12_mem_commutator (t : ℂ) :
    E12 t ∈ commutator (Matrix.SpecialLinearGroup (Fin 2) ℂ) := by
  rw [E12_eq_commutator t]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

lemma E21_mem_commutator (t : ℂ) :
    E21 t ∈ commutator (Matrix.SpecialLinearGroup (Fin 2) ℂ) := by
  rw [E21_eq_commutator t]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- Bruhat/Gauss 3-transvection decomposition for `M ∈ SL₂(ℂ)` with `M 1 0 ≠ 0`:
    `M = E₁₂((a - 1)/c) * E₂₁(c) * E₁₂((d - 1)/c)`. -/
lemma SL2C_eq_three_transvections (M : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hc : M.1 1 0 ≠ 0) :
    M = E12 ((M.1 0 0 - 1) / M.1 1 0) * E21 (M.1 1 0) * E12 ((M.1 1 1 - 1) / M.1 1 0) := by
  have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    have h := M.2
    rw [Matrix.det_fin_two] at h
    exact h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E12, E21, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [hc]
  · field_simp [hc]
    linear_combination -hdet
  · field_simp [hc]

/-- `SL₂(ℂ)` is perfect: every matrix in `SL₂(ℂ)` belongs to `commutator (SL₂(ℂ))`. -/
theorem SL2C_perfect :
    commutator (Matrix.SpecialLinearGroup (Fin 2) ℂ) = ⊤ := by
  rw [eq_top_iff]
  intro M _
  by_cases hc : M.1 1 0 ≠ 0
  · rw [SL2C_eq_three_transvections M hc]
    exact Subgroup.mul_mem _
      (Subgroup.mul_mem _ (E12_mem_commutator _) (E21_mem_commutator _))
      (E12_mem_commutator _)
  · push_neg at hc
    have hdet : M.1 0 0 * M.1 1 1 = 1 := by
      have h := M.2
      rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at h
      exact h
    have hd : M.1 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
    let M' : Matrix.SpecialLinearGroup (Fin 2) ℂ := M * E21 1
    have hc' : M'.1 1 0 ≠ 0 := by
      have hval : M'.1 1 0 = M.1 1 1 := by
        simp [M', E21, Matrix.mul_apply, Fin.sum_univ_two, hc]
      rw [hval]
      exact hd
    have hM' : M' ∈ commutator (Matrix.SpecialLinearGroup (Fin 2) ℂ) := by
      rw [SL2C_eq_three_transvections M' hc']
      exact Subgroup.mul_mem _
        (Subgroup.mul_mem _ (E12_mem_commutator _) (E21_mem_commutator _))
        (E12_mem_commutator _)
    have hM : M = M' * E21 (-1) := by
      have hinv : E21 1 * E21 (-1) = 1 := by
        rw [← E21_inv 1, mul_inv_cancel]
      calc M = M * 1 := (mul_one M).symm
        _ = M * (E21 1 * E21 (-1)) := by rw [hinv]
        _ = (M * E21 1) * E21 (-1) := (mul_assoc _ _ _).symm
    rw [hM]
    exact Subgroup.mul_mem _ hM' (E21_mem_commutator (-1))

/-- **Theorem 6 (`SL2C_not_solvable`)**:
    The special linear group `SL₂(ℂ)` is not solvable. -/
theorem SL2C_not_solvable :
    ¬ IsSolvable (Matrix.SpecialLinearGroup (Fin 2) ℂ) := by
  intro hsolv
  haveI : Nontrivial (Matrix.SpecialLinearGroup (Fin 2) ℂ) := ⟨⟨E12 1, 1, fun h => by
    have h01 : (E12 1).1 0 1 = (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ).1 0 1 := by rw [h]
    simp [E12] at h01⟩⟩
  exact ne_of_lt (IsSolvable.commutator_lt_top_of_nontrivial (G := Matrix.SpecialLinearGroup (Fin 2) ℂ))
    SL2C_perfect

end DG26.ProofCategoryBPicardVessiot
