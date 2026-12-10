import Proof_CategoryB_KovacicStructure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Category B Formalization: Complete Classification of Lie Subalgebras of `sl₂(ℂ)` and 1D Normalizers in `SL₂(ℂ)` (DG-26)

This module formalizes in the Lean 4 + Mathlib v4.21.0 kernel (zero `sorry`/`admit`/`axiom`):

1. **Definition of `sl₂(ℂ)`, dimension 3, and simplicity (`sl2C_simple`):**
   - `IsSl2 X := X.trace = 0`, `lieBracket X Y := X * Y - Y * X`.
   - Standard Chevalley basis `sl2H`, `sl2E`, `sl2F`, `finrank ℂ sl2Submodule = 3`.
   - `sl2C_simple`: Every nonzero Lie ideal `I` of `sl₂(ℂ)` equals all of `sl₂(ℂ)`.

2. **1D Normalizer Dichotomy in `SL₂(ℂ)` (`sl2C_1d_normalizer_borel_or_dihedral`):**
   - `normalizer1D X`: Subgroup of `g ∈ SL₂(ℂ)` scaling `X` under conjugation (`g X g⁻¹ = μ • X`).
   - Nilpotent case (`X.det = 0`): `IsBorelConjugate (normalizer1D X)`.
   - Semisimple case (`X.det ≠ 0`): `IsDihedralConjugate (normalizer1D X)`.

3. **Classification of 2D Lie Subalgebras (`sl2C_2d_is_borel`):**
   - Every 2-dimensional Lie subalgebra `L` of `sl₂(ℂ)` is conjugate in `SL₂(ℂ)` to the
     upper-triangular Borel subalgebra `b`.

4. **Master Infinitesimal Kovacic Classification (`sl2C_lie_subalgebra_classification`):**
   - Every Lie subalgebra `L` of `sl₂(ℂ)` satisfies the exact 4-way classification:
     (1) `L = ⊥` (dim 0, finite group case),
     (2) Borel-conjugate (dim 1 nilpotent or dim 2, Case 1),
     (3) 1D semisimple with dihedral-conjugate normalizer (Case 2), or
     (4) `L = sl₂(ℂ)` (dim 3, Case 4).
-/

namespace DG26.ProofCategoryBSL2Classification

noncomputable section

open Matrix DG26.ProofCategoryBKovacicStructure

-- ============================================================================
-- HELPER LEMMAS FOR 2×2 MATRICES AND SL₂(ℂ)
-- ============================================================================

private lemma trace_fin_two (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X.trace = X 0 0 + X 1 1 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]

private lemma sl2_entry_11 {X : Matrix (Fin 2) (Fin 2) ℂ} (h : X.trace = 0) :
    X 1 1 = -X 0 0 := by
  rw [trace_fin_two] at h
  linear_combination h

private lemma sl2_det_eq_one (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
  have h := A.2
  rw [Matrix.det_fin_two] at h
  exact h

private lemma sl2_mul_coe (A B : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    ((A * B : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = A.1 * B.1 :=
  rfl

private lemma sl2_mul_inv_val (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    A.1 * (A⁻¹).1 = 1 := by
  change (A * A⁻¹).1 = 1
  rw [mul_inv_cancel]
  rfl

private lemma sl2_inv_mul_val (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (A⁻¹).1 * A.1 = 1 := by
  change (A⁻¹ * A).1 = 1
  rw [inv_mul_cancel]
  rfl

private lemma sl2_coe_inv (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (A.1)⁻¹ = (A⁻¹).1 :=
  Matrix.inv_eq_right_inv (sl2_mul_inv_val A)

private lemma sl2_inv_val_eq (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (A⁻¹).1 = !![A.1 1 1, -A.1 0 1; -A.1 1 0, A.1 0 0] := by
  have hdet := sl2_det_eq_one A
  let B : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    ⟨!![A.1 1 1, -A.1 0 1; -A.1 1 0, A.1 0 0], by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linear_combination hdet⟩
  have hAB : A * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, sl2_mul_coe, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination hdet | ring
  have hinv : A⁻¹ = B := inv_eq_of_mul_eq_one_right hAB
  rw [hinv]

private lemma exists_sq_eq (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_eq_mul_self z
  exact ⟨w, by rw [sq, hw]⟩

-- ============================================================================
-- BLOCK 1: Definition of sl₂(ℂ), Dimension 3, and Simplicity (sl2C_simple)
-- ============================================================================

/-- Predicate defining `sl₂(ℂ)` as traceless `2 × 2` complex matrices. -/
def IsSl2 (X : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  X.trace = 0

/-- Lie bracket (commutator) on `2 × 2` complex matrices. -/
def lieBracket (X Y : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  X * Y - Y * X

/-- Standard Chevalley basis element `H = diag(1, -1)` of `sl₂(ℂ)`. -/
def sl2H : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, -1]

/-- Standard Chevalley basis element `E` (strictly upper-triangular) of `sl₂(ℂ)`. -/
def sl2E : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 1; 0, 0]

/-- Standard Chevalley basis element `F` (strictly lower-triangular) of `sl₂(ℂ)`. -/
def sl2F : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 0; 1, 0]

/-- `sl₂(ℂ)` as a `ℂ`-submodule of `M₂(ℂ)`. -/
def sl2Submodule : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {X | IsSl2 X}
  add_mem' := by
    intro X Y hX hY
    simp only [Set.mem_setOf_eq, IsSl2] at hX hY ⊢
    rw [Matrix.trace_add, hX, hY, add_zero]
  zero_mem' := by
    simp [IsSl2]
  smul_mem' := by
    intro c X hX
    simp only [Set.mem_setOf_eq, IsSl2] at hX ⊢
    rw [Matrix.trace_smul, hX, smul_zero]

/-- Explicit linear equivalence `sl₂(ℂ) ≃ₗ[ℂ] ℂ³`. -/
def sl2EquivFin3 : sl2Submodule ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun X := ![X.1 0 0, X.1 0 1, X.1 1 0]
  map_add' X Y := by
    ext i; fin_cases i <;> rfl
  map_smul' c X := by
    ext i; fin_cases i <;> rfl
  invFun v := ⟨!![v 0, v 1; v 2, -v 0], by
    simp [sl2Submodule, IsSl2, trace_fin_two]⟩
  left_inv X := by
    ext i j
    have h11 := sl2_entry_11 X.2
    fin_cases i <;> fin_cases j <;> simp [h11]
  right_inv v := by
    ext i; fin_cases i <;> rfl

/-- `sl₂(ℂ)` has complex dimension `3`. -/
theorem sl2C_finrank : Module.finrank ℂ sl2Submodule = 3 := by
  rw [sl2EquivFin3.finrank_eq, Module.finrank_fin_fun]

lemma sl2E_trace : sl2E.trace = 0 := by simp [sl2E, trace_fin_two]
lemma sl2F_trace : sl2F.trace = 0 := by simp [sl2F, trace_fin_two]

lemma lieBracket_H_F : lieBracket sl2H sl2F = (-2 : ℂ) • sl2F := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [lieBracket, sl2H, sl2F, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]; try ring)

lemma lieBracket_E_F : lieBracket sl2E sl2F = sl2H := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lieBracket, sl2H, sl2E, sl2F, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]

lemma sl2_decomp {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : Y.trace = 0) :
    Y = Y 0 0 • sl2H + Y 0 1 • sl2E + Y 1 0 • sl2F := by
  have h11 := sl2_entry_11 hY
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2H, sl2E, sl2F, h11]

/-- **Theorem 1 (`sl2C_simple`)**:
    `sl₂(ℂ)` is a simple Lie algebra: every nonzero ideal `I` of `sl₂(ℂ)` contains
    every traceless `2 × 2` complex matrix. -/
theorem sl2C_simple (I : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    (hTr : ∀ X ∈ I, X.trace = 0)
    (hIdeal : ∀ X ∈ I, ∀ Y : Matrix (Fin 2) (Fin 2) ℂ, Y.trace = 0 → lieBracket X Y ∈ I)
    (hNe : ∃ X ∈ I, X ≠ 0) :
    ∀ Y : Matrix (Fin 2) (Fin 2) ℂ, Y.trace = 0 → Y ∈ I := by
  -- Step 1: show sl2E ∈ I
  have hE : sl2E ∈ I := by
    obtain ⟨X, hXI, hXne⟩ := hNe
    have hX11 := sl2_entry_11 (hTr X hXI)
    have hXE : lieBracket X sl2E ∈ I := hIdeal X hXI sl2E sl2E_trace
    have hXEE : lieBracket (lieBracket X sl2E) sl2E ∈ I := hIdeal _ hXE sl2E sl2E_trace
    by_cases hc : X 1 0 ≠ 0
    · have hcalc : lieBracket (lieBracket X sl2E) sl2E = (-2 * X 1 0) • sl2E := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          (simp [lieBracket, sl2E, Matrix.mul_apply, Matrix.vecMul, dotProduct,
            Fin.sum_univ_two, hX11]; try ring)
      rw [hcalc] at hXEE
      have hsc : (-2 * X 1 0 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hc
      have hmem := I.smul_mem (-2 * X 1 0)⁻¹ hXEE
      rwa [smul_smul, inv_mul_cancel₀ hsc, one_smul] at hmem
    · push_neg at hc
      by_cases ha : X 0 0 ≠ 0
      · have hcalc : lieBracket X sl2E = (2 * X 0 0) • sl2E := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            (simp [lieBracket, sl2E, Matrix.mul_apply, Matrix.vecMul, dotProduct,
              Fin.sum_univ_two, hX11, hc]; try ring)
        rw [hcalc] at hXE
        have hsc : (2 * X 0 0 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) ha
        have hmem := I.smul_mem (2 * X 0 0)⁻¹ hXE
        rwa [smul_smul, inv_mul_cancel₀ hsc, one_smul] at hmem
      · push_neg at ha
        have hb : X 0 1 ≠ 0 := by
          intro hb0
          apply hXne
          ext i j
          fin_cases i <;> fin_cases j <;> simp [hX11, ha, hb0, hc]
        have hcalc : X = X 0 1 • sl2E := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [sl2E, hX11, ha, hc]
        rw [hcalc] at hXI
        have hmem := I.smul_mem (X 0 1)⁻¹ hXI
        rwa [smul_smul, inv_mul_cancel₀ hb, one_smul] at hmem
  -- Step 2: deduce sl2H ∈ I and sl2F ∈ I
  have hH : sl2H ∈ I := by
    have hEF := hIdeal sl2E hE sl2F sl2F_trace
    rwa [lieBracket_E_F] at hEF
  have hF : sl2F ∈ I := by
    have hHF := hIdeal sl2H hH sl2F sl2F_trace
    rw [lieBracket_H_F] at hHF
    have hmem := I.smul_mem (-2 : ℂ)⁻¹ hHF
    rwa [smul_smul, inv_mul_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0), one_smul] at hmem
  -- Step 3: span all of sl₂(ℂ)
  intro Y hY
  rw [sl2_decomp hY]
  exact I.add_mem (I.add_mem (I.smul_mem _ hH) (I.smul_mem _ hE)) (I.smul_mem _ hF)

-- ============================================================================
-- BLOCK 2: 1D Normalizer Dichotomy in SL₂(ℂ)
-- ============================================================================

/-- The 1D normalizer subgroup in `SL₂(ℂ)` of the line `ℂ · X`:
    `{g ∈ SL₂(ℂ) | ∃ μ ∈ ℂ, g X g⁻¹ = μ • X}`. -/
def normalizer1D (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ) where
  carrier := {g | ∃ μ : ℂ, (g : Matrix (Fin 2) (Fin 2) ℂ) * X * (g⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = μ • X}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro g h ⟨μ, hμ⟩ ⟨ν, hν⟩
    rw [sl2_coe_inv] at hμ hν
    refine ⟨ν * μ, ?_⟩
    rw [sl2_coe_inv]
    have hinv : ((g * h)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) = h⁻¹ * g⁻¹ := mul_inv_rev g h
    rw [hinv, sl2_mul_coe, sl2_mul_coe]
    calc
      (g.1 * h.1) * X * ((h⁻¹).1 * (g⁻¹).1)
          = g.1 * (h.1 * X * (h⁻¹).1) * (g⁻¹).1 := by simp only [Matrix.mul_assoc]
      _ = g.1 * (ν • X) * (g⁻¹).1 := by rw [hν]
      _ = ν • (g.1 * X * (g⁻¹).1) := by simp [Matrix.mul_smul, Matrix.smul_mul]
      _ = ν • (μ • X) := by rw [hμ]
      _ = (ν * μ) • X := by rw [smul_smul]
  inv_mem' := by
    rintro g ⟨μ, hμ⟩
    rw [sl2_coe_inv] at hμ
    by_cases hX : X = 0
    · exact ⟨1, by simp [hX]⟩
    · have hμ0 : μ ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hμ
        have hX0 : X = 0 := by
          calc
            X = (g⁻¹).1 * (g.1 * X * (g⁻¹).1) * g.1 := by
              calc
                X = 1 * X * 1 := by simp
                _ = ((g⁻¹).1 * g.1) * X * ((g⁻¹).1 * g.1) := by rw [sl2_inv_mul_val]
                _ = (g⁻¹).1 * (g.1 * X * (g⁻¹).1) * g.1 := by simp only [Matrix.mul_assoc]
            _ = (g⁻¹).1 * 0 * g.1 := by rw [hμ]
            _ = 0 := by simp
        exact hX hX0
      refine ⟨μ⁻¹, ?_⟩
      rw [sl2_coe_inv, inv_inv]
      have hstep : (g⁻¹).1 * (g.1 * X * (g⁻¹).1) * g.1 = μ • ((g⁻¹).1 * X * g.1) := by
        rw [hμ]
        simp [Matrix.mul_smul, Matrix.smul_mul]
      have hlhs : (g⁻¹).1 * (g.1 * X * (g⁻¹).1) * g.1 = X := by
        calc
          (g⁻¹).1 * (g.1 * X * (g⁻¹).1) * g.1
              = ((g⁻¹).1 * g.1) * X * ((g⁻¹).1 * g.1) := by simp only [Matrix.mul_assoc]
          _ = 1 * X * 1 := by rw [sl2_inv_mul_val]
          _ = X := by simp
      rw [hlhs] at hstep
      have hsc := congrArg (fun M => μ⁻¹ • M) hstep.symm
      dsimp only at hsc
      rwa [smul_smul, inv_mul_cancel₀ hμ0, one_smul] at hsc

/-- Conjugation normal form for a nonzero nilpotent element of `sl₂(ℂ)`:
    there exists `P ∈ SL₂(ℂ)` and `d ≠ 0` with `P X P⁻¹ = !![0, d; 0, 0]`. -/
lemma sl2_nilpotent_conjugate {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hTr : X.trace = 0) (hNe : X ≠ 0) (hDet : X.det = 0) :
    ∃ (P : Matrix.SpecialLinearGroup (Fin 2) ℂ) (d : ℂ), d ≠ 0 ∧
      (P : Matrix (Fin 2) (Fin 2) ℂ) * X * (P⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = !![0, d; 0, 0] := by
  have h11 := sl2_entry_11 hTr
  rw [Matrix.det_fin_two, h11] at hDet
  by_cases hc : X 1 0 = 0
  · have ha : X 0 0 = 0 := by
      have ha2 : X 0 0 * X 0 0 = 0 := by
        rw [hc] at hDet
        linear_combination -hDet
      exact mul_self_eq_zero.mp ha2
    have hb : X 0 1 ≠ 0 := by
      intro hb0
      apply hNe
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h11, ha, hb0, hc]
    refine ⟨1, X 0 1, hb, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h11, ha, hc]
  · let P : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
      ⟨!![0, -(X 1 0)⁻¹; X 1 0, -X 0 0], by
        rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        field_simp [hc]⟩
    refine ⟨P, -(X 1 0)⁻¹, neg_ne_zero.mpr (inv_ne_zero hc), ?_⟩
    rw [sl2_coe_inv, sl2_inv_val_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h11]
    · field_simp [hc]
    · field_simp [hc]
    · linear_combination X 1 0 * hDet
    · field_simp [hc]; ring

/-- Conjugation normal form for a semisimple (`det ≠ 0`) element of `sl₂(ℂ)`:
    there exists `P ∈ SL₂(ℂ)` and `λ ≠ 0` with `P X P⁻¹ = !![λ, 0; 0, -λ]`. -/
lemma sl2_semisimple_conjugate {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hTr : X.trace = 0) (hDet : X.det ≠ 0) :
    ∃ (P : Matrix.SpecialLinearGroup (Fin 2) ℂ) (μ : ℂ), μ ≠ 0 ∧
      (P : Matrix (Fin 2) (Fin 2) ℂ) * X * (P⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = !![μ, 0; 0, -μ] := by
  have h11 := sl2_entry_11 hTr
  have hdet_eq : X.det = -(X 0 0 ^ 2 + X 0 1 * X 1 0) := by
    rw [Matrix.det_fin_two, h11]; ring
  by_cases hc : X 1 0 = 0
  · have ha : X 0 0 ≠ 0 := by
      intro ha0
      apply hDet
      rw [hdet_eq, ha0, hc]; ring
    let P : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
      ⟨!![1, X 0 1 / (2 * X 0 0); 0, 1], by
        rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        ring⟩
    refine ⟨P, X 0 0, ha, ?_⟩
    rw [sl2_coe_inv, sl2_inv_val_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h11, hc]
    field_simp [ha]; ring
  · obtain ⟨μ, hμ2⟩ := exists_sq_eq (X 0 0 ^ 2 + X 0 1 * X 1 0)
    have hμ0 : μ ≠ 0 := by
      intro h0
      apply hDet
      rw [hdet_eq, ← hμ2, h0]; ring
    let Q : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
      ⟨!![(X 0 0 + μ) / (2 * μ * X 1 0), X 0 0 - μ; 1 / (2 * μ), X 1 0], by
        rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        field_simp [hμ0, hc]; ring⟩
    refine ⟨Q⁻¹, μ, hμ0, ?_⟩
    rw [sl2_coe_inv, inv_inv]
    have hXQ : X * Q.1 = Q.1 * !![μ, 0; 0, -μ] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Q, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h11]
      · field_simp [hμ0, hc]; linear_combination -(4 * μ ^ 2 * X 1 0) * hμ2
      · linear_combination -hμ2
      · field_simp [hμ0, hc]; ring
      · ring
    calc
      (Q⁻¹).1 * X * Q.1 = (Q⁻¹).1 * (X * Q.1) := by rw [Matrix.mul_assoc]
      _ = (Q⁻¹).1 * (Q.1 * !![μ, 0; 0, -μ]) := by rw [hXQ]
      _ = ((Q⁻¹).1 * Q.1) * !![μ, 0; 0, -μ] := by rw [Matrix.mul_assoc]
      _ = !![μ, 0; 0, -μ] := by rw [sl2_inv_mul_val, Matrix.one_mul]

/-- **Theorem 2a (`sl2C_1d_normalizer_nilpotent_borel`)**:
    For any nonzero nilpotent `X ∈ sl₂(ℂ)`, its 1D normalizer in `SL₂(ℂ)` is Borel-conjugate. -/
theorem sl2C_1d_normalizer_nilpotent_borel {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hTr : X.trace = 0) (hNe : X ≠ 0) (hDet : X.det = 0) :
    IsBorelConjugate (normalizer1D X) := by
  obtain ⟨P, d, hd, hP⟩ := sl2_nilpotent_conjugate hTr hNe hDet
  rw [sl2_coe_inv] at hP
  refine ⟨P, ?_⟩
  intro g hg
  obtain ⟨μ, hμ⟩ := hg
  rw [sl2_coe_inv] at hμ
  set M : Matrix.SpecialLinearGroup (Fin 2) ℂ := P * g * P⁻¹
  have hMconj : M.1 * !![0, d; 0, 0] * (M⁻¹).1 = μ • !![0, d; 0, 0] := by
    rw [← hP]
    have hMinv : M⁻¹ = P * g⁻¹ * P⁻¹ := by simp only [M]; group
    rw [hMinv]
    have hMval : M.1 = P.1 * g.1 * (P⁻¹).1 := rfl
    rw [hMval]
    calc
      (P.1 * g.1 * (P⁻¹).1) * (P.1 * X * (P⁻¹).1) * (P * g⁻¹ * P⁻¹).1
          = P.1 * g.1 * ((P⁻¹).1 * P.1) * X * ((P⁻¹).1 * P.1) * (g⁻¹).1 * (P⁻¹).1 := by
              simp only [sl2_mul_coe, Matrix.mul_assoc]
      _ = P.1 * (g.1 * X * (g⁻¹).1) * (P⁻¹).1 := by
              simp only [sl2_inv_mul_val, Matrix.mul_one, Matrix.mul_assoc]
      _ = P.1 * (μ • X) * (P⁻¹).1 := by rw [hμ]
      _ = μ • (P.1 * X * (P⁻¹).1) := by simp [Matrix.mul_smul, Matrix.smul_mul]
  have hMmul : M.1 * !![0, d; 0, 0] = (μ • !![0, d; 0, 0]) * M.1 := by
    calc
      M.1 * !![0, d; 0, 0] = (M.1 * !![0, d; 0, 0]) * ((M⁻¹).1 * M.1) := by
        rw [sl2_inv_mul_val, Matrix.mul_one]
      _ = (M.1 * !![0, d; 0, 0] * (M⁻¹).1) * M.1 := by simp only [Matrix.mul_assoc]
      _ = (μ • !![0, d; 0, 0]) * M.1 := by rw [hMconj]
  have h11 := congrFun (congrFun hMmul 1) 1
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h11
  rcases h11 with hM10 | hd0
  · exact hM10
  · exact absurd hd0 hd

/-- **Theorem 2b (`sl2C_1d_normalizer_semisimple_dihedral`)**:
    For any semisimple (`det ≠ 0`) `X ∈ sl₂(ℂ)`, its 1D normalizer in `SL₂(ℂ)` is
    dihedral-conjugate. -/
theorem sl2C_1d_normalizer_semisimple_dihedral {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hTr : X.trace = 0) (hDet : X.det ≠ 0) :
    IsDihedralConjugate (normalizer1D X) := by
  obtain ⟨P, lam, hlam, hP⟩ := sl2_semisimple_conjugate hTr hDet
  rw [sl2_coe_inv] at hP
  refine ⟨P, ?_⟩
  intro g hg
  obtain ⟨μ, hμ⟩ := hg
  rw [sl2_coe_inv] at hμ
  set M : Matrix.SpecialLinearGroup (Fin 2) ℂ := P * g * P⁻¹
  have hMconj : M.1 * !![lam, 0; 0, -lam] * (M⁻¹).1 = μ • !![lam, 0; 0, -lam] := by
    rw [← hP]
    have hMinv : M⁻¹ = P * g⁻¹ * P⁻¹ := by simp only [M]; group
    rw [hMinv]
    have hMval : M.1 = P.1 * g.1 * (P⁻¹).1 := rfl
    rw [hMval]
    calc
      (P.1 * g.1 * (P⁻¹).1) * (P.1 * X * (P⁻¹).1) * (P * g⁻¹ * P⁻¹).1
          = P.1 * g.1 * ((P⁻¹).1 * P.1) * X * ((P⁻¹).1 * P.1) * (g⁻¹).1 * (P⁻¹).1 := by
              simp only [sl2_mul_coe, Matrix.mul_assoc]
      _ = P.1 * (g.1 * X * (g⁻¹).1) * (P⁻¹).1 := by
              simp only [sl2_inv_mul_val, Matrix.mul_one, Matrix.mul_assoc]
      _ = P.1 * (μ • X) * (P⁻¹).1 := by rw [hμ]
      _ = μ • (P.1 * X * (P⁻¹).1) := by simp [Matrix.mul_smul, Matrix.smul_mul]
  have hMmul : M.1 * !![lam, 0; 0, -lam] = (μ • !![lam, 0; 0, -lam]) * M.1 := by
    calc
      M.1 * !![lam, 0; 0, -lam] = (M.1 * !![lam, 0; 0, -lam]) * ((M⁻¹).1 * M.1) := by
        rw [sl2_inv_mul_val, Matrix.mul_one]
      _ = (M.1 * !![lam, 0; 0, -lam] * (M⁻¹).1) * M.1 := by simp only [Matrix.mul_assoc]
      _ = (μ • !![lam, 0; 0, -lam]) * M.1 := by rw [hMconj]
  have h00 := congrFun (congrFun hMmul 0) 0
  have h01 := congrFun (congrFun hMmul 0) 1
  have h10 := congrFun (congrFun hMmul 1) 0
  have h11 := congrFun (congrFun hMmul 1) 1
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h00 h01 h10 h11
  by_cases hμ1 : μ = 1
  · left
    subst hμ1
    constructor
    · have : (2 * lam) * M.1 0 1 = 0 := by linear_combination -h01
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hlam)
    · have : (2 * lam) * M.1 1 0 = 0 := by linear_combination h10
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hlam)
  · right
    have h1m : (1 - μ) * lam ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (Ne.symm hμ1)) hlam
    constructor
    · have : ((1 - μ) * lam) * M.1 0 0 = 0 := by linear_combination h00
      exact (mul_eq_zero.mp this).resolve_left h1m
    · have : ((1 - μ) * lam) * M.1 1 1 = 0 := by linear_combination h11
      exact (mul_eq_zero.mp this).resolve_left h1m

/-- **Theorem 2 (`sl2C_1d_normalizer_borel_or_dihedral`)**:
    Dichotomy for the 1D normalizer in `SL₂(ℂ)` of any nonzero `X ∈ sl₂(ℂ)`:
    - if `X.det = 0` (nilpotent), `normalizer1D X` is Borel-conjugate;
    - if `X.det ≠ 0` (semisimple), `normalizer1D X` is dihedral-conjugate. -/
theorem sl2C_1d_normalizer_borel_or_dihedral {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hTr : X.trace = 0) (hNe : X ≠ 0) :
    (X.det = 0 → IsBorelConjugate (normalizer1D X)) ∧
    (X.det ≠ 0 → IsDihedralConjugate (normalizer1D X)) :=
  ⟨fun hDet => sl2C_1d_normalizer_nilpotent_borel hTr hNe hDet,
   fun hDet => sl2C_1d_normalizer_semisimple_dihedral hTr hDet⟩

-- ============================================================================
-- BLOCK 3: Classification of 2D Lie Subalgebras of sl₂(ℂ) (sl2C_2d_is_borel)
-- ============================================================================

/-- Every 2-dimensional subspace of `M₂(ℂ)` contains a nonzero singular (`det = 0`) matrix. -/
private lemma exists_nonzero_det_zero_in_2d (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hIndep : ∀ u v : ℂ, u • X + v • Y = 0 → u = 0 ∧ v = 0) :
    ∃ N : Matrix (Fin 2) (Fin 2) ℂ, (∃ u v : ℂ, N = u • X + v • Y) ∧ N ≠ 0 ∧ N.det = 0 := by
  let A : ℂ := X.det
  let B : ℂ := X 0 0 * Y 1 1 + Y 0 0 * X 1 1 - X 0 1 * Y 1 0 - Y 0 1 * X 1 0
  let C : ℂ := Y.det
  have hdet_comb : ∀ u v : ℂ, (u • X + v • Y).det = A * u ^ 2 + B * u * v + C * v ^ 2 := by
    intro u v
    simp only [A, B, C, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  by_cases hA : A = 0
  · refine ⟨(1 : ℂ) • X + (0 : ℂ) • Y, ⟨1, 0, rfl⟩, ?_, ?_⟩
    · intro h0
      exact one_ne_zero (hIndep 1 0 h0).1
    · rw [hdet_comb, hA]; ring
  · obtain ⟨δ, hδ⟩ := exists_sq_eq (B ^ 2 - 4 * A * C)
    let u : ℂ := (-B + δ) / (2 * A)
    refine ⟨u • X + (1 : ℂ) • Y, ⟨u, 1, rfl⟩, ?_, ?_⟩
    · intro h0
      exact one_ne_zero (hIndep u 1 h0).2
    · rw [hdet_comb]
      have h2A : (2 * A : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hA
      have hcalc : A * u ^ 2 + B * u * 1 + C * 1 ^ 2 = (δ ^ 2 - (B ^ 2 - 4 * A * C)) / (4 * A) := by
        simp only [u]
        field_simp [hA, h2A]
        ring
      rw [hcalc, hδ, sub_self, zero_div]

private lemma conj_lieBracket (P : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    P.1 * lieBracket X Y * (P⁻¹).1 = lieBracket (P.1 * X * (P⁻¹).1) (P.1 * Y * (P⁻¹).1) := by
  simp only [lieBracket, Matrix.mul_sub, Matrix.sub_mul]
  have h1 : (P.1 * X * (P⁻¹).1) * (P.1 * Y * (P⁻¹).1) = P.1 * (X * Y) * (P⁻¹).1 := by
    calc
      (P.1 * X * (P⁻¹).1) * (P.1 * Y * (P⁻¹).1)
          = P.1 * X * ((P⁻¹).1 * P.1) * Y * (P⁻¹).1 := by simp only [Matrix.mul_assoc]
      _ = P.1 * X * 1 * Y * (P⁻¹).1 := by rw [sl2_inv_mul_val]
      _ = P.1 * (X * Y) * (P⁻¹).1 := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  have h2 : (P.1 * Y * (P⁻¹).1) * (P.1 * X * (P⁻¹).1) = P.1 * (Y * X) * (P⁻¹).1 := by
    calc
      (P.1 * Y * (P⁻¹).1) * (P.1 * X * (P⁻¹).1)
          = P.1 * Y * ((P⁻¹).1 * P.1) * X * (P⁻¹).1 := by simp only [Matrix.mul_assoc]
      _ = P.1 * Y * 1 * X * (P⁻¹).1 := by rw [sl2_inv_mul_val]
      _ = P.1 * (Y * X) * (P⁻¹).1 := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [h1, h2]

private lemma conj_trace (P : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (P.1 * X * (P⁻¹).1).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, sl2_inv_mul_val, Matrix.one_mul]

/-- **Theorem 3 (`sl2C_2d_is_borel`)**:
    Every 2-dimensional Lie subalgebra `L` of `sl₂(ℂ)` is conjugate in `SL₂(ℂ)` to the
    upper-triangular Borel subalgebra. -/
theorem sl2C_2d_is_borel (L : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    (hTr : ∀ X ∈ L, X.trace = 0)
    (hLie : ∀ X ∈ L, ∀ Y ∈ L, lieBracket X Y ∈ L)
    (hDim : Module.finrank ℂ L = 2) :
    ∃ P : Matrix.SpecialLinearGroup (Fin 2) ℂ, ∀ X ∈ L,
      ((P : Matrix (Fin 2) (Fin 2) ℂ) * X * (P⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)) 1 0 = 0 := by
  let b : Basis (Fin 2) ℂ L := Module.finBasisOfFinrankEq ℂ L hDim
  have hIndep : ∀ u v : ℂ, u • (b 0 : Matrix (Fin 2) (Fin 2) ℂ) +
      v • (b 1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 → u = 0 ∧ v = 0 := by
    intro u v huv
    have hL : u • b 0 + v • b 1 = (0 : L) := by
      apply Subtype.ext
      exact huv
    have hsum : ∑ i : Fin 2, (![u, v] i) • b i = (0 : L) := by
      simpa [Fin.sum_univ_two] using hL
    have hzero := Fintype.linearIndependent_iff.mp b.linearIndependent ![u, v] hsum
    exact ⟨hzero 0, hzero 1⟩
  obtain ⟨N, ⟨u, v, rfl⟩, hNne, hNdet⟩ :=
    exists_nonzero_det_zero_in_2d (b 0).1 (b 1).1 hIndep
  have hNL : u • (b 0).1 + v • (b 1).1 ∈ L :=
    L.add_mem (L.smul_mem u (b 0).2) (L.smul_mem v (b 1).2)
  set Nmat := u • (b 0).1 + v • (b 1).1
  obtain ⟨P, d, hd, hPN⟩ := sl2_nilpotent_conjugate (hTr Nmat hNL) hNne hNdet
  rw [sl2_coe_inv] at hPN
  refine ⟨P, ?_⟩
  intro Z hZL
  rw [sl2_coe_inv]
  by_contra hW10
  set W : Matrix (Fin 2) (Fin 2) ℂ := P.1 * Z * (P⁻¹).1
  have hWtr : W.trace = 0 := by
    rw [conj_trace]
    exact hTr Z hZL
  have hNZL : lieBracket Nmat Z ∈ L := hLie Nmat hNL Z hZL
  set U : Matrix (Fin 2) (Fin 2) ℂ := P.1 * lieBracket Nmat Z * (P⁻¹).1
  have hU_eq : U = lieBracket !![0, d; 0, 0] W := by
    simp only [U, W, conj_lieBracket, hPN]
  have hU10 : U 1 0 = 0 := by
    rw [hU_eq]
    simp [lieBracket, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hU00 : U 0 0 = d * W 1 0 := by
    rw [hU_eq]
    simp [lieBracket, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  -- Show Nmat, [Nmat, Z], Z are 3 linearly independent elements in L
  let v3 : Fin 3 → L := ![⟨Nmat, hNL⟩, ⟨lieBracket Nmat Z, hNZL⟩, ⟨Z, hZL⟩]
  have hLI : LinearIndependent ℂ v3 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmat : c 0 • Nmat + c 1 • lieBracket Nmat Z + c 2 • Z = 0 := by
      have hc' := congrArg Subtype.val hc
      simpa [v3, Fin.sum_univ_three, add_assoc] using hc'
    have hconj0 : c 0 • (P.1 * Nmat * (P⁻¹).1) + c 1 • U + c 2 • W = 0 := by
      calc
        c 0 • (P.1 * Nmat * (P⁻¹).1) + c 1 • U + c 2 • W
            = P.1 * (c 0 • Nmat + c 1 • lieBracket Nmat Z + c 2 • Z) * (P⁻¹).1 := by
                simp only [U, W, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = P.1 * 0 * (P⁻¹).1 := by rw [hmat]
        _ = 0 := by simp
    rw [hPN] at hconj0
    have hc2 : c 2 = 0 := by
      have e10 := congrFun (congrFun hconj0 1) 0
      simp [hU10] at e10
      exact e10.resolve_right hW10
    have hc1 : c 1 = 0 := by
      have e00 := congrFun (congrFun hconj0 0) 0
      simp [hc2, hU00] at e00
      rcases e00 with h | h | h
      · exact h
      · exact absurd h hd
      · exact absurd h hW10
    have hc0 : c 0 = 0 := by
      have e01 := congrFun (congrFun hconj0 0) 1
      simp [hc1, hc2] at e01
      exact e01.resolve_right hd
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  have hcard : Fintype.card (Fin 3) ≤ Module.finrank ℂ L := hLI.fintype_card_le_finrank
  rw [Fintype.card_fin, hDim] at hcard
  omega

-- ============================================================================
-- BLOCK 4: Master Infinitesimal Kovacic Classification
-- ============================================================================

/-- **Theorem 4 (`sl2C_lie_subalgebra_classification`)**:
    Complete classification of all Lie subalgebras `L` of `sl₂(ℂ)` into the exact
    4 infinitesimal Kovacic cases:
    - Case 3 (finite): `L = ⊥` (dimension 0),
    - Case 1 (Borel): `L` is conjugate in `SL₂(ℂ)` to a subalgebra of upper-triangular
      matrices (dimension 1 nilpotent or dimension 2),
    - Case 2 (dihedral): `L` is 1-dimensional spanned by a semisimple `X` (`det X ≠ 0`)
      whose 1D normalizer in `SL₂(ℂ)` is dihedral-conjugate,
    - Case 4 (`SL₂(ℂ)`): `L = sl₂(ℂ)` (dimension 3). -/
theorem sl2C_lie_subalgebra_classification (L : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    (hTr : ∀ X ∈ L, X.trace = 0)
    (hLie : ∀ X ∈ L, ∀ Y ∈ L, lieBracket X Y ∈ L) :
    L = ⊥ ∨
    (∃ P : Matrix.SpecialLinearGroup (Fin 2) ℂ, ∀ X ∈ L,
      ((P : Matrix (Fin 2) (Fin 2) ℂ) * X * (P⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)) 1 0 = 0) ∨
    (∃ X ∈ L, X ≠ 0 ∧ X.det ≠ 0 ∧ (∀ Y ∈ L, ∃ c : ℂ, Y = c • X) ∧
      IsDihedralConjugate (normalizer1D X)) ∨
    (∀ Y : Matrix (Fin 2) (Fin 2) ℂ, Y.trace = 0 → Y ∈ L) := by
  have hle : L ≤ sl2Submodule := fun X hX => hTr X hX
  have hfd_sl2 : FiniteDimensional ℂ sl2Submodule :=
    Module.Finite.equiv sl2EquivFin3.symm
  have hfin_le : Module.finrank ℂ L ≤ 3 := by
    calc
      Module.finrank ℂ L ≤ Module.finrank ℂ sl2Submodule := Submodule.finrank_mono hle
      _ = 3 := sl2C_finrank
  have hcases : Module.finrank ℂ L = 0 ∨ Module.finrank ℂ L = 1 ∨
      Module.finrank ℂ L = 2 ∨ Module.finrank ℂ L = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · -- Dimension 0: L = ⊥
    left
    have hfd_L : FiniteDimensional ℂ L :=
      Submodule.finiteDimensional_of_le hle
    exact (Submodule.finrank_eq_zero (S := L)).mp h0
  · -- Dimension 1: nilpotent (Borel) or semisimple (dihedral normalizer)
    let b : Basis (Fin 1) ℂ L := Module.finBasisOfFinrankEq ℂ L h1
    let X : Matrix (Fin 2) (Fin 2) ℂ := (b 0).1
    have hXL : X ∈ L := (b 0).2
    have hXne : X ≠ 0 := by
      intro hX0
      have hb0 : b 0 = 0 := Subtype.ext hX0
      exact b.ne_zero 0 hb0
    have hSpan : ∀ Y ∈ L, ∃ c : ℂ, Y = c • X := by
      intro Y hYL
      refine ⟨b.repr ⟨Y, hYL⟩ 0, ?_⟩
      have hrep := b.sum_repr ⟨Y, hYL⟩
      have hval := congrArg Subtype.val hrep
      simpa [X] using hval.symm
    by_cases hDet : X.det = 0
    · right; left
      obtain ⟨P, d, _, hPX⟩ := sl2_nilpotent_conjugate (hTr X hXL) hXne hDet
      rw [sl2_coe_inv] at hPX
      refine ⟨P, ?_⟩
      intro Y hYL
      rw [sl2_coe_inv]
      obtain ⟨c, rfl⟩ := hSpan Y hYL
      calc
        (P.1 * (c • X) * (P⁻¹).1) 1 0
            = (c • (P.1 * X * (P⁻¹).1)) 1 0 := by simp [Matrix.mul_smul, Matrix.smul_mul]
        _ = (c • !![0, d; 0, 0]) 1 0 := by rw [hPX]
        _ = 0 := by simp
    · right; right; left
      exact ⟨X, hXL, hXne, hDet, hSpan,
        sl2C_1d_normalizer_semisimple_dihedral (hTr X hXL) hDet⟩
  · -- Dimension 2: Borel-conjugate
    right; left
    exact sl2C_2d_is_borel L hTr hLie h2
  · -- Dimension 3: L = sl₂(ℂ)
    right; right; right
    have heq : L = sl2Submodule :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [h3, sl2C_finrank])
    intro Y hY
    rw [heq]
    exact hY

-- ============================================================================
-- AXIOM CERTIFICATION (strictly [propext, Classical.choice, Quot.sound])
-- ============================================================================


end

end DG26.ProofCategoryBSL2Classification
