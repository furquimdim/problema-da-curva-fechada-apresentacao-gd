import Proof_CategoryB_PicardVessiot
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Category B Formalization: Kovacic Subgroup Solvability Structure & Liouville Exclusion of Elliptic Potentials (DG-26)

This module formalizes in the Lean 4 + Mathlib v4.21.0 kernel (zero `sorry`/`admit`/`axiom`):

1. **Algebraic structure of the 4 Kovacic cases in `SL₂(ℂ)`:**
   - `IsBorelConjugate G`: `G` is conjugate in `SL₂(ℂ)` to a subgroup of upper-triangular matrices.
   - `IsDihedralConjugate G`: `G` is conjugate in `SL₂(ℂ)` to a subgroup of diagonal and
     anti-diagonal matrices (`D_∞`).
   - `IsFiniteSubgroup G`: `G` is a finite subgroup of `SL₂(ℂ)`.
   - `borel_is_solvable`: Every Borel-conjugate subgroup of `SL₂(ℂ)` is solvable (metabelian,
     `derivedSeries G 2 = ⊥`).
   - `dihedral_is_solvable`: Every dihedral-conjugate subgroup of `SL₂(ℂ)` is solvable
     (metabelian, `derivedSeries G 2 = ⊥`).
   - `SL2C_not_borel_dihedral_finite`: `⊤ : Subgroup SL₂(ℂ)` is neither Borel-conjugate,
     nor dihedral-conjugate, nor finite.
   - `kovacic_dichotomy_bridge`: If `G` satisfies the Kovacic 4-way classification and is
     neither Borel-conjugate, dihedral-conjugate, nor finite, then `G = ⊤ ∧ ¬ IsSolvable G`.

2. **Formal exclusion of elliptic ($g = 1$) potentials via Liouville's theorem:**
   - `entire_doubly_periodic_is_const`: Every entire doubly-periodic function `f : ℂ → ℂ`
     with `ℝ`-linearly independent periods `ω₁, ω₂` is constant (`∀ z, f z = f 0`).
   - `twoParam_potential_not_elliptic`: For every `κ₀ ≠ 0` and `α ≠ 0`, the entire function
     `g(z) = κ₀ * exp(2 i α sin z)` is not doubly periodic for any `ℝ`-linearly independent
     pair of periods `(ω₁, ω₂)`.
-/

namespace DG26.ProofCategoryBKovacicStructure

open Matrix DG26.ProofCategoryBPicardVessiot

-- ============================================================================
-- BLOCK 1: Algebraic Structure of the 4 Kovacic Cases in SL₂(ℂ)
-- ============================================================================

/-- Kovacic Case 1: `G` is conjugate in `SL₂(ℂ)` to a subgroup of the Borel subgroup of
    upper-triangular matrices. -/
def IsBorelConjugate (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) : Prop :=
  ∃ P : Matrix.SpecialLinearGroup (Fin 2) ℂ, ∀ g ∈ G,
    ((P * g * P⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0

/-- Kovacic Case 2: `G` is conjugate in `SL₂(ℂ)` to a subgroup of the infinite dihedral
    subgroup `D_∞` of diagonal and anti-diagonal matrices in `SL₂(ℂ)`. -/
def IsDihedralConjugate (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) : Prop :=
  ∃ P : Matrix.SpecialLinearGroup (Fin 2) ℂ, ∀ g ∈ G,
    let M := ((P * g * P⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
    (M 0 1 = 0 ∧ M 1 0 = 0) ∨ (M 0 0 = 0 ∧ M 1 1 = 0)

/-- Kovacic Case 3: `G` is a finite subgroup of `SL₂(ℂ)`. -/
def IsFiniteSubgroup (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) : Prop :=
  Set.Finite (G : Set (Matrix.SpecialLinearGroup (Fin 2) ℂ))

private lemma sl2_det_eq_one (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
  have h := A.2
  rw [Matrix.det_fin_two] at h
  exact h

private lemma sl2_mul_entry (A B : Matrix.SpecialLinearGroup (Fin 2) ℂ) (i j : Fin 2) :
    (A * B).1 i j = A.1 i 0 * B.1 0 j + A.1 i 1 * B.1 1 j := by
  change (A.1 * B.1) i j = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma sl2_inv_eq (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    A⁻¹.1 = !![A.1 1 1, -A.1 0 1; -A.1 1 0, A.1 0 0] :=
  congrArg Subtype.val (Matrix.SpecialLinearGroup.SL2_inv_expl A)

lemma sl2_inv_entry_00 (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    A⁻¹.1 0 0 = A.1 1 1 := by
  rw [sl2_inv_eq]; rfl

lemma sl2_inv_entry_01 (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    A⁻¹.1 0 1 = -A.1 0 1 := by
  rw [sl2_inv_eq]; rfl

lemma sl2_inv_entry_10 (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    A⁻¹.1 1 0 = -A.1 1 0 := by
  rw [sl2_inv_eq]; rfl

lemma sl2_inv_entry_11 (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    A⁻¹.1 1 1 = A.1 0 0 := by
  rw [sl2_inv_eq]; rfl

private lemma conj_mul (P x y : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    P * (x * y) * P⁻¹ = (P * x * P⁻¹) * (P * y * P⁻¹) := by
  group

private lemma conj_inv (P x : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    P * x⁻¹ * P⁻¹ = (P * x * P⁻¹)⁻¹ := by
  group

private lemma conj_one (P : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    P * 1 * P⁻¹ = 1 := by
  group

private lemma conj_inj (P x y : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (h : P * x * P⁻¹ = P * y * P⁻¹) : x = y := by
  have h1 := congrArg (fun M => P⁻¹ * M * P) h
  simpa [mul_assoc] using h1

/-- **Theorem 1 (`borel_is_solvable`)**:
    Every Borel-conjugate subgroup `G ≤ SL₂(ℂ)` is solvable (in fact metabelian,
    `derivedSeries G 2 = ⊥`). -/
theorem borel_is_solvable (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hB : IsBorelConjugate G) : IsSolvable G := by
  obtain ⟨P, hP⟩ := hB
  -- Unipotent subgroup U = {g ∈ G | (P g P⁻¹)₀₀ = 1}
  let U : Subgroup G :=
    { carrier := {g : G | (P * g.1 * P⁻¹).1 0 0 = 1}
      one_mem' := by
        show (P * (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) * P⁻¹).1 0 0 = 1
        rw [conj_one]; rfl
      mul_mem' := by
        intro x y hx hy
        show (P * (x.1 * y.1) * P⁻¹).1 0 0 = 1
        rw [conj_mul, sl2_mul_entry, hx, hy, hP y.1 y.2]
        ring
      inv_mem' := by
        intro x hx
        show (P * x.1⁻¹ * P⁻¹).1 0 0 = 1
        rw [conj_inv, sl2_inv_entry_00]
        have hdet := sl2_det_eq_one (P * x.1 * P⁻¹)
        rw [hx, hP x.1 x.2] at hdet
        linear_combination hdet }
  -- Step 1: derivedSeries G 1 = ⁅⊤, ⊤⁆ ≤ U
  have h1 : derivedSeries G 1 ≤ U := by
    rw [derivedSeries_succ, derivedSeries_zero, Subgroup.commutator_le]
    intro x _ y _
    show (P * (x.1 * y.1 * x.1⁻¹ * y.1⁻¹) * P⁻¹).1 0 0 = 1
    set A := P * x.1 * P⁻¹
    set B := P * y.1 * P⁻¹
    have hA10 : A.1 1 0 = 0 := hP x.1 x.2
    have hB10 : B.1 1 0 = 0 := hP y.1 y.2
    have hAdet := sl2_det_eq_one A
    have hBdet := sl2_det_eq_one B
    rw [hA10] at hAdet
    rw [hB10] at hBdet
    have hconj : P * (x.1 * y.1 * x.1⁻¹ * y.1⁻¹) * P⁻¹ = A * B * A⁻¹ * B⁻¹ := by
      simp only [A, B]; group
    rw [hconj]
    have hAB10 : (A * B).1 1 0 = 0 := by rw [sl2_mul_entry, hA10, hB10]; ring
    have hAinv10 : A⁻¹.1 1 0 = 0 := by rw [sl2_inv_entry_10, hA10]; ring
    have hBinv10 : B⁻¹.1 1 0 = 0 := by rw [sl2_inv_entry_10, hB10]; ring
    have hABAinv10 : (A * B * A⁻¹).1 1 0 = 0 := by rw [sl2_mul_entry, hAB10, hAinv10]; ring
    rw [sl2_mul_entry, hBinv10, sl2_mul_entry, hAinv10, sl2_mul_entry, hB10,
      sl2_inv_entry_00, sl2_inv_entry_00]
    linear_combination B.1 0 0 * B.1 1 1 * hAdet + hBdet
  -- Step 2: U is abelian, so ⁅U, U⁆ = ⊥
  have h2 : derivedSeries G 2 = ⊥ := by
    rw [eq_bot_iff, derivedSeries_succ, Subgroup.commutator_le]
    intro a ha b hb
    have haU : a ∈ U := h1 ha
    have hbU : b ∈ U := h1 hb
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    ext1
    apply conj_inj P
    rw [Subgroup.coe_mul, Subgroup.coe_mul, conj_mul, conj_mul]
    set A := P * a.1 * P⁻¹
    set B := P * b.1 * P⁻¹
    have hA00 : A.1 0 0 = 1 := haU
    have hB00 : B.1 0 0 = 1 := hbU
    have hA10 : A.1 1 0 = 0 := hP a.1 a.2
    have hB10 : B.1 1 0 = 0 := hP b.1 b.2
    have hA11 : A.1 1 1 = 1 := by
      have h := sl2_det_eq_one A; rw [hA00, hA10] at h; linear_combination h
    have hB11 : B.1 1 1 = 1 := by
      have h := sl2_det_eq_one B; rw [hB00, hB10] at h; linear_combination h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2_mul_entry, hA00, hB00, hA10, hB10, hA11, hB11, add_comm]
  exact ⟨⟨2, h2⟩⟩

/-- **Theorem 2 (`dihedral_is_solvable`)**:
    Every dihedral-conjugate subgroup `G ≤ SL₂(ℂ)` is solvable (in fact metabelian,
    `derivedSeries G 2 = ⊥`). -/
theorem dihedral_is_solvable (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hD : IsDihedralConjugate G) : IsSolvable G := by
  obtain ⟨P, hP⟩ := hD
  -- Diagonal subgroup D = {g ∈ G | (P g P⁻¹) is diagonal}
  let D : Subgroup G :=
    { carrier := {g : G | (P * g.1 * P⁻¹).1 0 1 = 0 ∧ (P * g.1 * P⁻¹).1 1 0 = 0}
      one_mem' := by
        show (P * (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) * P⁻¹).1 0 1 = 0 ∧
          (P * (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) * P⁻¹).1 1 0 = 0
        rw [conj_one]; simp
      mul_mem' := by
        intro x y ⟨hx01, hx10⟩ ⟨hy01, hy10⟩
        constructor
        · show (P * (x.1 * y.1) * P⁻¹).1 0 1 = 0
          rw [conj_mul, sl2_mul_entry, hx01, hy01]; ring
        · show (P * (x.1 * y.1) * P⁻¹).1 1 0 = 0
          rw [conj_mul, sl2_mul_entry, hx10, hy10]; ring
      inv_mem' := by
        intro x ⟨hx01, hx10⟩
        constructor
        · show (P * x.1⁻¹ * P⁻¹).1 0 1 = 0
          rw [conj_inv, sl2_inv_entry_01, hx01]; ring
        · show (P * x.1⁻¹ * P⁻¹).1 1 0 = 0
          rw [conj_inv, sl2_inv_entry_10, hx10]; ring }
  -- Step 1: derivedSeries G 1 = ⁅⊤, ⊤⁆ ≤ D
  have h1 : derivedSeries G 1 ≤ D := by
    rw [derivedSeries_succ, derivedSeries_zero, Subgroup.commutator_le]
    intro x _ y _
    set A := P * x.1 * P⁻¹
    set B := P * y.1 * P⁻¹
    have hconj : P * (x.1 * y.1 * x.1⁻¹ * y.1⁻¹) * P⁻¹ = A * B * A⁻¹ * B⁻¹ := by
      simp only [A, B]; group
    have hA := hP x.1 x.2
    have hB := hP y.1 y.2
    change (A.1 0 1 = 0 ∧ A.1 1 0 = 0) ∨ (A.1 0 0 = 0 ∧ A.1 1 1 = 0) at hA
    change (B.1 0 1 = 0 ∧ B.1 1 0 = 0) ∨ (B.1 0 0 = 0 ∧ B.1 1 1 = 0) at hB
    show (P * (x.1 * y.1 * x.1⁻¹ * y.1⁻¹) * P⁻¹).1 0 1 = 0 ∧
         (P * (x.1 * y.1 * x.1⁻¹ * y.1⁻¹) * P⁻¹).1 1 0 = 0
    rw [hconj]
    rcases hA with ⟨hA01, hA10⟩ | ⟨hA00, hA11⟩ <;>
    rcases hB with ⟨hB01, hB10⟩ | ⟨hB00, hB11⟩
    · constructor <;>
        simp [sl2_mul_entry, sl2_inv_entry_00, sl2_inv_entry_01, sl2_inv_entry_10, sl2_inv_entry_11,
          hA01, hA10, hB01, hB10]
    · constructor <;>
        simp [sl2_mul_entry, sl2_inv_entry_00, sl2_inv_entry_01, sl2_inv_entry_10, sl2_inv_entry_11,
          hA01, hA10, hB00, hB11]
    · constructor <;>
        simp [sl2_mul_entry, sl2_inv_entry_00, sl2_inv_entry_01, sl2_inv_entry_10, sl2_inv_entry_11,
          hA00, hA11, hB01, hB10]
    · constructor <;>
        simp [sl2_mul_entry, sl2_inv_entry_00, sl2_inv_entry_01, sl2_inv_entry_10, sl2_inv_entry_11,
          hA00, hA11, hB00, hB11]
  -- Step 2: D is abelian, so derivedSeries G 2 = ⊥
  have h2 : derivedSeries G 2 = ⊥ := by
    rw [eq_bot_iff, derivedSeries_succ, Subgroup.commutator_le]
    intro a ha b hb
    obtain ⟨hA01, hA10⟩ := h1 ha
    obtain ⟨hB01, hB10⟩ := h1 hb
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    ext1
    apply conj_inj P
    rw [Subgroup.coe_mul, Subgroup.coe_mul, conj_mul, conj_mul]
    set A := P * a.1 * P⁻¹
    set B := P * b.1 * P⁻¹
    change A.1 0 1 = 0 at hA01
    change A.1 1 0 = 0 at hA10
    change B.1 0 1 = 0 at hB01
    change B.1 1 0 = 0 at hB10
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2_mul_entry, hA01, hA10, hB01, hB10, mul_comm]
  exact ⟨⟨2, h2⟩⟩

private lemma top_SL2C_not_solvable :
    ¬ IsSolvable (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) := by
  intro hsolv
  haveI : IsSolvable (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) := hsolv
  have hSL : IsSolvable (Matrix.SpecialLinearGroup (Fin 2) ℂ) :=
    solvable_of_surjective
      (f := (Subgroup.topEquiv :
        (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) ≃*
          Matrix.SpecialLinearGroup (Fin 2) ℂ).toMonoidHom)
      Subgroup.topEquiv.surjective
  exact SL2C_not_solvable hSL

/-- **Theorem 3 (`SL2C_not_borel_dihedral_finite`)**:
    `⊤ : Subgroup SL₂(ℂ)` is neither Borel-conjugate, nor dihedral-conjugate, nor finite. -/
theorem SL2C_not_borel_dihedral_finite :
    ¬ IsBorelConjugate (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) ∧
    ¬ IsDihedralConjugate (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) ∧
    ¬ IsFiniteSubgroup (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) := by
  refine ⟨fun hB => top_SL2C_not_solvable (borel_is_solvable _ hB),
    fun hD => top_SL2C_not_solvable (dihedral_is_solvable _ hD), ?_⟩
  intro hfin
  haveI : Finite (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) := hfin
  let u : ℕ → (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) := fun n =>
    ⟨⟨!![1, (n : ℂ); 0, 1], by simp [Matrix.det_fin_two]⟩, Subgroup.mem_top _⟩
  have hinj : Function.Injective u := by
    intro m n hmn
    have h01 := congr_arg (fun g : (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) =>
      (g.val : Matrix (Fin 2) (Fin 2) ℂ) 0 1) hmn
    simp [u] at h01
    exact_mod_cast h01
  exact not_finite_iff_infinite.mpr (Infinite.of_injective u hinj) hfin

/-- **Theorem 4 (`kovacic_dichotomy_bridge`)**:
    Under the Kovacic 4-case classification of algebraic subgroups `G ≤ SL₂(ℂ)`,
    ruling out Cases 1, 2, and 3 forces `G = ⊤` and non-solvability `¬ IsSolvable G`. -/
theorem kovacic_dichotomy_bridge (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hKov : IsBorelConjugate G ∨ IsDihedralConjugate G ∨ IsFiniteSubgroup G ∨ G = ⊤)
    (hNotB : ¬ IsBorelConjugate G)
    (hNotD : ¬ IsDihedralConjugate G)
    (hNotF : ¬ IsFiniteSubgroup G) :
    G = ⊤ ∧ ¬ IsSolvable G := by
  have hG : G = ⊤ := by
    rcases hKov with hB | hD | hF | hT
    · exact (hNotB hB).elim
    · exact (hNotD hD).elim
    · exact (hNotF hF).elim
    · exact hT
  refine ⟨hG, ?_⟩
  rw [hG]
  exact top_SL2C_not_solvable

-- ============================================================================
-- BLOCK 2: Formal Exclusion of Elliptic (g = 1) Potentials via Liouville's Theorem
-- ============================================================================

private lemma periodic_int_mul (f : ℂ → ℂ) (ω : ℂ) (hper : ∀ z : ℂ, f (z + ω) = f z)
    (n : ℤ) : ∀ z : ℂ, f (z + ((n : ℝ) : ℂ) * ω) = f z := by
  induction n using Int.induction_on with
  | zero =>
    intro z
    simp
  | succ k ih =>
    intro z
    have hstep : z + (((k + 1 : ℤ) : ℝ) : ℂ) * ω = (z + (((k : ℤ) : ℝ) : ℂ) * ω) + ω := by
      push_cast; ring
    rw [hstep, hper, ih]
  | pred k ih =>
    intro z
    have hstep : (z + (((-(k : ℤ) - 1 : ℤ) : ℝ) : ℂ) * ω) + ω =
        z + (((-(k : ℤ) : ℤ) : ℝ) : ℂ) * ω := by
      push_cast; ring
    rw [← hper (z + (((-(k : ℤ) - 1 : ℤ) : ℝ) : ℂ) * ω), hstep, ih]

/-- **Theorem 5 (`entire_doubly_periodic_is_const`)**:
    Every entire doubly-periodic function `f : ℂ → ℂ` with `ℝ`-linearly independent
    periods `ω₁, ω₂` (`ω₁.re * ω₂.im - ω₁.im * ω₂.re ≠ 0`) is constant (`∀ z, f z = f 0`). -/
theorem entire_doubly_periodic_is_const
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (ω₁ ω₂ : ℂ) (hlin : ω₁.re * ω₂.im - ω₁.im * ω₂.re ≠ 0)
    (hper₁ : ∀ z : ℂ, f (z + ω₁) = f z)
    (hper₂ : ∀ z : ℂ, f (z + ω₂) = f z) :
    ∀ z : ℂ, f z = f 0 := by
  -- Fundamental parallelogram parametrization φ : [0,1] × [0,1] → ℂ
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let φ : ℝ × ℝ → ℂ := fun p => f ((p.1 : ℂ) * ω₁ + (p.2 : ℂ) * ω₂)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hφ : Continuous φ :=
    hf.continuous.comp
      (((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).add
       ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have hrange : Set.range f ⊆ φ '' K := by
    rintro _ ⟨z, rfl⟩
    let Δ : ℝ := ω₁.re * ω₂.im - ω₁.im * ω₂.re
    let a : ℝ := (z.re * ω₂.im - z.im * ω₂.re) / Δ
    let b : ℝ := (ω₁.re * z.im - ω₁.im * z.re) / Δ
    have hz : z = (a : ℂ) * ω₁ + (b : ℂ) * ω₂ := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, a, b, Δ]
        field_simp [hlin]
        ring
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, a, b, Δ]
        field_simp [hlin]
        ring
    let r₁ : ℝ := Int.fract a
    let r₂ : ℝ := Int.fract b
    refine ⟨(r₁, r₂), ⟨⟨Int.fract_nonneg a, (Int.fract_lt_one a).le⟩,
      ⟨Int.fract_nonneg b, (Int.fract_lt_one b).le⟩⟩, ?_⟩
    show f ((r₁ : ℂ) * ω₁ + (r₂ : ℂ) * ω₂) = f z
    have ha : (a : ℂ) = (r₁ : ℂ) + ((⌊a⌋ : ℝ) : ℂ) := by
      have h : a = Int.fract a + (⌊a⌋ : ℝ) := (Int.fract_add_floor a).symm
      exact_mod_cast h
    have hb : (b : ℂ) = (r₂ : ℂ) + ((⌊b⌋ : ℝ) : ℂ) := by
      have h : b = Int.fract b + (⌊b⌋ : ℝ) := (Int.fract_add_floor b).symm
      exact_mod_cast h
    have hsplit : z = (((r₁ : ℂ) * ω₁ + (r₂ : ℂ) * ω₂) + ((⌊a⌋ : ℝ) : ℂ) * ω₁) +
        ((⌊b⌋ : ℝ) : ℂ) * ω₂ := by
      rw [hz, ha, hb]; ring
    rw [hsplit, periodic_int_mul f ω₂ hper₂ ⌊b⌋, periodic_int_mul f ω₁ hper₁ ⌊a⌋]
  have hbdd : Bornology.IsBounded (Set.range f) :=
    (hK.image hφ).isBounded.subset hrange
  intro z
  exact hf.apply_eq_apply_of_bounded hbdd z 0

/-- **Theorem 6 (`twoParam_potential_not_elliptic`)**:
    For every `κ₀ ≠ 0` and `α ≠ 0`, the entire function
    `g(z) = κ₀ * exp(2 i α sin z)` is not doubly periodic for any `ℝ`-linearly independent
    pair of periods `(ω₁, ω₂)`. -/
theorem twoParam_potential_not_elliptic (κ₀ α : ℝ) (hκ : κ₀ ≠ 0) (hα : α ≠ 0) :
    let g : ℂ → ℂ := fun z => (κ₀ : ℂ) * Complex.exp (2 * Complex.I * (α : ℂ) * Complex.sin z)
    ¬ ∃ ω₁ ω₂ : ℂ, ω₁.re * ω₂.im - ω₁.im * ω₂.re ≠ 0 ∧
      (∀ z : ℂ, g (z + ω₁) = g z) ∧ (∀ z : ℂ, g (z + ω₂) = g z) := by
  intro g ⟨ω₁, ω₂, hlin, hper₁, hper₂⟩
  have hg : Differentiable ℂ g :=
    (Complex.differentiable_exp.comp
      (Complex.differentiable_sin.const_mul (2 * Complex.I * (α : ℂ)))).const_mul (κ₀ : ℂ)
  have hconst := entire_doubly_periodic_is_const g hg ω₁ ω₂ hlin hper₁ hper₂
  have heq : g Complex.I = g 0 := hconst Complex.I
  have hnorm : ‖g Complex.I‖ = ‖g 0‖ := congrArg norm heq
  -- Evaluate ‖g 0‖ = |κ₀|
  have h0 : ‖g 0‖ = |κ₀| := by
    simp [g]
  -- Evaluate ‖g I‖ = |κ₀| * exp(-2 * α * sinh 1)
  have hsinI : Complex.sin Complex.I = (Real.sinh 1 : ℂ) * Complex.I := by
    have h := Complex.sin_mul_I (1 : ℂ)
    rw [one_mul] at h
    rw [h, ← Complex.ofReal_one, Complex.ofReal_sinh]
  have harg : 2 * Complex.I * (α : ℂ) * Complex.sin Complex.I = ((-2 * α * Real.sinh 1 : ℝ) : ℂ) := by
    rw [hsinI]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hI : ‖g Complex.I‖ = |κ₀| * Real.exp (-2 * α * Real.sinh 1) := by
    simp only [g, harg, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal]
  rw [hI, h0] at hnorm
  have habs : |κ₀| ≠ 0 := abs_ne_zero.mpr hκ
  have hexp : Real.exp (-2 * α * Real.sinh 1) = 1 :=
    mul_left_cancel₀ habs (hnorm.trans (mul_one |κ₀|).symm)
  have hzero : -2 * α * Real.sinh 1 = 0 :=
    Real.exp_injective (hexp.trans Real.exp_zero.symm)
  have hsinh : Real.sinh 1 ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr one_pos)
  have hprod : -2 * α ≠ 0 := mul_ne_zero (by norm_num) hα
  exact mul_ne_zero hprod hsinh hzero

end DG26.ProofCategoryBKovacicStructure
