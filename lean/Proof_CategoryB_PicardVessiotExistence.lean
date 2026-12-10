import Proof_CategoryB_Liouvillian
import Proof_CategoryB_KovacicStructure
import Proof_CategoryB_SL2Classification
import Proof_CategoryB_FiniteGapObstruction
import Proof_Theorem6_Residual
import Mathlib.Order.Zorn
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Category B Formalization: Picard–Vessiot Ring Existence (Zorn), 2D Borel Normalizer Closure, Disconnected Normalizer Bridge & Non-Rationality of `ψ(s) = κ₀ exp(2 i α sin s)` (DG-26)

This module formalizes in the Lean 4 + Mathlib v4.21.0 kernel (zero `sorry`/`admit`/`axiom`,
axioms strictly `[propext, Classical.choice, Quot.sound]`):

1. **`exists_maximal_diffIdeal`** (van der Put & Singer, Prop. 1.20):
   Every proper differential ideal `I` of a commutative differential ring `(R, D)` is contained
   in a maximal proper differential ideal `𝔪`, via Zorn's Lemma (`zorn_le_nonempty₀`).

2. **`quotient_simple_diffRing_constants_isUnit`**:
   For any maximal proper differential ideal `𝔪` of `(R, D)`, the quotient `R ⧸ 𝔪` inherits a
   well-defined differential ring structure `quotientDiffRing D 𝔪 h𝔪`, is a **simple**
   differential ring (its only differential ideals are `⊥` and `⊤`), and every nonzero constant
   `c ∈ R ⧸ 𝔪` (`D̄ c = 0`, `c ≠ 0`) is a unit (`IsUnit c`), so the ring of constants is a field.

3. **`sl2C_2d_normalizer_is_borel` & `sl2C_normalizer_of_2d_subalgebra_is_borel`**:
   Every `g ∈ SL₂(ℂ)` normalizing the standard 2D Borel subalgebra `standardBorel` of `sl₂(ℂ)`
   is upper-triangular (`g 1 0 = 0`), and for every 2-dimensional Lie subalgebra `L` of `sl₂(ℂ)`,
   the full normalizer subgroup `normalizerSubalgebra L` in `SL₂(ℂ)` is Borel-conjugate
   (`IsBorelConjugate`).

4. **`sl2C_disconnected_normalizer_kovacic_bridge`**:
   Any subgroup `G ≤ SL₂(ℂ)` (possibly disconnected) normalizing a proper nonzero Lie subalgebra
   `L` of `sl₂(ℂ)` (`L ≠ ⊥` and `L ≠ sl₂(ℂ)`) is either Borel-conjugate or dihedral-conjugate,
   and hence solvable (`IsSolvable G`).

5. **`twoParam_psi_not_trig_rational`**:
   For every `κ₀ ≠ 0` and `α ≠ 0`, `ψ(s) = κ₀ exp(2 i α sin s)` is neither a trigonometric
   polynomial nor a trigonometric rational function `P(e^{is}) / Q(e^{is})` with
   `Q(e^{is}) ≠ 0` on `ℝ`, proved via the Fourier–Bessel representation (`besselJNat_eq_fourier_coeff`)
   and asymptotic dominance of the leading Bessel mode `J_n(2α)`.
-/

namespace DG26.ProofCategoryBPicardVessiotExistence

noncomputable section

open scoped BigOperators
open Matrix Complex Real MeasureTheory intervalIntegral
open DG26.ProofCategoryBLiouvillian
open DG26.ProofCategoryBKovacicStructure
open DG26.ProofCategoryBSL2Classification
open DG26.ProofCategoryBFiniteGapObstruction
open DG26.ProofTheorem6Residual

-- ============================================================================
-- BLOCK 1: Picard–Vessiot Ring Construction via Zorn's Lemma
--          (van der Put & Singer, Prop. 1.20)
-- ============================================================================

/-- An ideal `I` of a commutative differential ring `(R, D)` is a *differential ideal*
    if it is closed under the derivation `D`. -/
def IsDiffIdeal {R : Type*} [CommRing R]
    (D : DifferentialRing R) (I : Ideal R) : Prop :=
  ∀ x ∈ I, D.D x ∈ I

/-- **Theorem 1 (`exists_maximal_diffIdeal`, van der Put & Singer Prop. 1.20)**:
    Every proper differential ideal `I` of a commutative differential ring `(R, D)` is
    contained in a maximal proper differential ideal `𝔪`. -/
theorem exists_maximal_diffIdeal {R : Type*} [CommRing R]
    (D : DifferentialRing R)
    (I : Ideal R) (hI_ne : I ≠ ⊤) (hI_diff : IsDiffIdeal D I) :
    ∃ 𝔪 : Ideal R, I ≤ 𝔪 ∧ 𝔪 ≠ ⊤ ∧ IsDiffIdeal D 𝔪 ∧
      ∀ J : Ideal R, 𝔪 ≤ J → J ≠ ⊤ → IsDiffIdeal D J → J = 𝔪 := by
  let S : Set (Ideal R) := { J : Ideal R | J ≠ ⊤ ∧ IsDiffIdeal D J }
  have hZorn : ∃ 𝔪, I ≤ 𝔪 ∧ Maximal (fun J => J ∈ S) 𝔪 := by
    refine zorn_le_nonempty₀ S ?_ I ⟨hI_ne, hI_diff⟩
    intro c hcS hcChain y hyc
    have hcNe : c.Nonempty := ⟨y, hyc⟩
    refine ⟨sSup c, ?_, fun J hJc => le_sSup hJc⟩
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : R) ∈ sSup c := by rw [htop]; trivial
      rw [Submodule.mem_sSup_of_directed hcNe hcChain.directedOn] at h1
      obtain ⟨J, hJc, h1J⟩ := h1
      exact (hcS hJc).1 (Ideal.eq_top_of_isUnit_mem J h1J isUnit_one)
    · intro x hx
      rw [Submodule.mem_sSup_of_directed hcNe hcChain.directedOn] at hx ⊢
      obtain ⟨J, hJc, hxJ⟩ := hx
      exact ⟨J, hJc, (hcS hJc).2 x hxJ⟩
  obtain ⟨𝔪, hI_le, h𝔪_max⟩ := hZorn
  refine ⟨𝔪, hI_le, h𝔪_max.prop.1, h𝔪_max.prop.2, ?_⟩
  intro J h𝔪J hJ_ne hJ_diff
  exact le_antisymm (h𝔪_max.le_of_ge ⟨hJ_ne, hJ_diff⟩ h𝔪J) h𝔪J

-- ============================================================================
-- BLOCK 2: Quotient Differential Ring, Simplicity & Field of Constants
-- ============================================================================

/-- The induced differential ring structure on `R ⧸ 𝔪` for any differential ideal `𝔪` of `(R, D)`. -/
def quotientDiffRing {R : Type*} [CommRing R]
    (D : DifferentialRing R) (𝔪 : Ideal R) (h𝔪 : IsDiffIdeal D 𝔪) :
    DifferentialRing (R ⧸ 𝔪) where
  D x := Quotient.liftOn' x (fun r => Ideal.Quotient.mk 𝔪 (D.D r)) (by
    intro a b hab
    have hsub : a - b ∈ 𝔪 := (Submodule.quotientRel_def 𝔪).mp hab
    have hDsub : D.D a - D.D b ∈ 𝔪 := by
      rw [← D.map_sub]
      exact h𝔪 (a - b) hsub
    exact Ideal.Quotient.eq.mpr hDsub)
  map_add x y := by
    refine Quotient.inductionOn₂' x y (fun a b => ?_)
    change Ideal.Quotient.mk 𝔪 (D.D (a + b)) =
      Ideal.Quotient.mk 𝔪 (D.D a) + Ideal.Quotient.mk 𝔪 (D.D b)
    rw [D.map_add, map_add]
  map_mul x y := by
    refine Quotient.inductionOn₂' x y (fun a b => ?_)
    change Ideal.Quotient.mk 𝔪 (D.D (a * b)) =
      Ideal.Quotient.mk 𝔪 (D.D a) * Ideal.Quotient.mk 𝔪 b +
      Ideal.Quotient.mk 𝔪 a * Ideal.Quotient.mk 𝔪 (D.D b)
    rw [D.map_mul, map_add, map_mul, map_mul]

lemma quotientDiffRing_mk {R : Type*} [CommRing R]
    (D : DifferentialRing R) (𝔪 : Ideal R) (h𝔪 : IsDiffIdeal D 𝔪) (r : R) :
    (quotientDiffRing D 𝔪 h𝔪).D (Ideal.Quotient.mk 𝔪 r) = Ideal.Quotient.mk 𝔪 (D.D r) :=
  rfl

/-- If `𝔪` is a maximal proper differential ideal of `(R, D)`, then `R ⧸ 𝔪` is a
    simple differential ring (its only differential ideals are `⊥` and `⊤`). -/
theorem quotient_is_simple_diffRing {R : Type*} [CommRing R]
    (D : DifferentialRing R)
    (𝔪 : Ideal R) (h𝔪_diff : IsDiffIdeal D 𝔪)
    (h𝔪_max : ∀ J : Ideal R, 𝔪 ≤ J → J ≠ ⊤ → IsDiffIdeal D J → J = 𝔪) :
    ∀ J : Ideal (R ⧸ 𝔪), IsDiffIdeal (quotientDiffRing D 𝔪 h𝔪_diff) J → J = ⊥ ∨ J = ⊤ := by
  intro J hJ_diff
  let K : Ideal R := J.comap (Ideal.Quotient.mk 𝔪)
  have hle : 𝔪 ≤ K := by
    intro x hx
    change Ideal.Quotient.mk 𝔪 x ∈ J
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact J.zero_mem
  have hK_diff : IsDiffIdeal D K := by
    intro x hx
    change Ideal.Quotient.mk 𝔪 (D.D x) ∈ J
    rw [← quotientDiffRing_mk D 𝔪 h𝔪_diff x]
    exact hJ_diff (Ideal.Quotient.mk 𝔪 x) hx
  by_cases hK_top : K = ⊤
  · right
    have h1K : (1 : R) ∈ K := by rw [hK_top]; trivial
    have h1J : (1 : R ⧸ 𝔪) ∈ J := by
      simpa [K] using h1K
    exact Ideal.eq_top_of_isUnit_mem J h1J isUnit_one
  · left
    have hK_eq : K = 𝔪 := h𝔪_max K hle hK_top hK_diff
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hxK : x ∈ K := hy
    rw [hK_eq] at hxK
    rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact hxK

/-- In any nontrivial simple differential ring `(S, DS)`, every nonzero constant
    (`DS.D c = 0`, `c ≠ 0`) is invertible (`IsUnit c`), so the constants form a field. -/
theorem simple_diffRing_constants_isUnit {S : Type*} [CommRing S] [Nontrivial S]
    (DS : DifferentialRing S)
    (hSimple : ∀ J : Ideal S, IsDiffIdeal DS J → J = ⊥ ∨ J = ⊤)
    (c : S) (hc_const : DS.D c = 0) (hc_ne : c ≠ 0) :
    IsUnit c := by
  let J : Ideal S := Ideal.span {c}
  have hJ_diff : IsDiffIdeal DS J := by
    intro x hx
    rw [Ideal.mem_span_singleton] at hx ⊢
    obtain ⟨r, rfl⟩ := hx
    refine ⟨DS.D r, ?_⟩
    rw [DS.map_mul, hc_const, zero_mul, zero_add]
  have hJ_ne_bot : J ≠ ⊥ := by
    intro hbot
    have hcJ : c ∈ J := Ideal.subset_span (Set.mem_singleton c)
    rw [hbot, Ideal.mem_bot] at hcJ
    exact hc_ne hcJ
  have hJ_top : J = ⊤ := (hSimple J hJ_diff).resolve_left hJ_ne_bot
  have h1J : (1 : S) ∈ J := by rw [hJ_top]; trivial
  rw [Ideal.mem_span_singleton] at h1J
  obtain ⟨r, hr⟩ := h1J
  exact isUnit_of_mul_eq_one c r hr.symm

/-- **Theorem 2 (`quotient_simple_diffRing_constants_isUnit`)**:
    For any maximal proper differential ideal `𝔪` of `(R, D)`, the quotient `R ⧸ 𝔪` is a
    simple differential ring whose nonzero constants are all units (hence the constants form a field). -/
theorem quotient_simple_diffRing_constants_isUnit {R : Type*} [CommRing R]
    (D : DifferentialRing R)
    (𝔪 : Ideal R) (h𝔪_ne : 𝔪 ≠ ⊤) (h𝔪_diff : IsDiffIdeal D 𝔪)
    (h𝔪_max : ∀ J : Ideal R, 𝔪 ≤ J → J ≠ ⊤ → IsDiffIdeal D J → J = 𝔪) :
    (∀ J : Ideal (R ⧸ 𝔪), IsDiffIdeal (quotientDiffRing D 𝔪 h𝔪_diff) J → J = ⊥ ∨ J = ⊤) ∧
    (∀ c : R ⧸ 𝔪, (quotientDiffRing D 𝔪 h𝔪_diff).D c = 0 → c ≠ 0 → IsUnit c) := by
  have hSimple := quotient_is_simple_diffRing D 𝔪 h𝔪_diff h𝔪_max
  haveI : Nontrivial (R ⧸ 𝔪) := Ideal.Quotient.nontrivial h𝔪_ne
  exact ⟨hSimple, fun c hc_const hc_ne =>
    simple_diffRing_constants_isUnit (quotientDiffRing D 𝔪 h𝔪_diff) hSimple c hc_const hc_ne⟩

-- ============================================================================
-- BLOCK 3: 2D Borel Normalizer Closure in SL₂(ℂ)
-- ============================================================================

private lemma sl2_det_eq_one' (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
  have h := A.2
  rw [Matrix.det_fin_two] at h
  exact h

private lemma sl2_mul_inv_val' (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    A.1 * (A⁻¹).1 = 1 := by
  change (A * A⁻¹).1 = 1
  rw [mul_inv_cancel]; rfl

private lemma sl2_inv_mul_val' (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (A⁻¹).1 * A.1 = 1 := by
  change (A⁻¹ * A).1 = 1
  rw [inv_mul_cancel]; rfl

private lemma sl2_coe_inv' (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (A.1)⁻¹ = (A⁻¹).1 :=
  Matrix.inv_eq_right_inv (sl2_mul_inv_val' A)

private lemma sl2_inv_val_eq' (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (A⁻¹).1 = !![A.1 1 1, -A.1 0 1; -A.1 1 0, A.1 0 0] := by
  have hdet := sl2_det_eq_one' A
  let B : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    ⟨!![A.1 1 1, -A.1 0 1; -A.1 1 0, A.1 0 0], by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linear_combination hdet⟩
  have hAB : A * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination hdet | ring
  have hinv : A⁻¹ = B := inv_eq_of_mul_eq_one_right hAB
  rw [hinv]

/-- The standard 2-dimensional upper-triangular Borel subalgebra of `sl₂(ℂ)`:
    traceless `2 × 2` complex matrices with `(1, 0)` entry equal to `0`. -/
def standardBorel : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := { X | X.trace = 0 ∧ X 1 0 = 0 }
  add_mem' := by
    intro X Y ⟨hXtr, hX10⟩ ⟨hYtr, hY10⟩
    exact ⟨by rw [Matrix.trace_add, hXtr, hYtr, add_zero], by simp [hX10, hY10]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' := by
    intro c X ⟨hXtr, hX10⟩
    exact ⟨by rw [Matrix.trace_smul, hXtr, smul_zero], by simp [hX10]⟩

/-- Explicit linear equivalence `standardBorel ≃ₗ[ℂ] ℂ²`. -/
def standardBorelEquivFin2 : standardBorel ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun X := ![X.1 0 0, X.1 0 1]
  map_add' X Y := by ext i; fin_cases i <;> rfl
  map_smul' c X := by ext i; fin_cases i <;> rfl
  invFun v := ⟨!![v 0, v 1; 0, -v 0], by
    constructor
    · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    · simp⟩
  left_inv X := by
    ext i j
    have htr : X.1 0 0 + X.1 1 1 = 0 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using X.2.1
    have h11 : X.1 1 1 = -X.1 0 0 := by linear_combination htr
    have h10 : X.1 1 0 = 0 := X.2.2
    fin_cases i <;> fin_cases j <;> simp [h11, h10]
  right_inv v := by ext i; fin_cases i <;> rfl

lemma standardBorel_finrank : Module.finrank ℂ standardBorel = 2 := by
  rw [standardBorelEquivFin2.finrank_eq, Module.finrank_fin_fun]

/-- **Theorem 3a (`sl2C_2d_normalizer_is_borel`)**:
    Every `g ∈ SL₂(ℂ)` that normalizes `standardBorel` is upper-triangular (`g 1 0 = 0`). -/
theorem sl2C_2d_normalizer_is_borel (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hNorm : ∀ X ∈ standardBorel,
      (g : Matrix (Fin 2) (Fin 2) ℂ) * X * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ ∈ standardBorel) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
  have hE : sl2E ∈ standardBorel := ⟨sl2E_trace, by simp [sl2E]⟩
  have hconj := (hNorm sl2E hE).2
  rw [sl2_coe_inv', sl2_inv_val_eq'] at hconj
  have hcalc : (g.1 * sl2E * !![g.1 1 1, -g.1 0 1; -g.1 1 0, g.1 0 0]) 1 0 =
      -(g.1 1 0 * g.1 1 0) := by
    simp [sl2E, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hcalc] at hconj
  have hsq : g.1 1 0 * g.1 1 0 = 0 := neg_eq_zero.mp hconj
  exact mul_self_eq_zero.mp hsq

/-- Conjugation by `P ∈ SL₂(ℂ)` as a linear equivalence on `M₂(ℂ)`. -/
def conjLinearEquiv (P : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ ≃ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := P.1 * X * (P⁻¹).1
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul]
  invFun Y := (P⁻¹).1 * Y * P.1
  left_inv X := by
    calc (P⁻¹).1 * (P.1 * X * (P⁻¹).1) * P.1
        = ((P⁻¹).1 * P.1) * X * ((P⁻¹).1 * P.1) := by simp only [Matrix.mul_assoc]
      _ = 1 * X * 1 := by rw [sl2_inv_mul_val']
      _ = X := by simp
  right_inv Y := by
    calc P.1 * ((P⁻¹).1 * Y * P.1) * (P⁻¹).1
        = (P.1 * (P⁻¹).1) * Y * (P.1 * (P⁻¹).1) := by simp only [Matrix.mul_assoc]
      _ = 1 * Y * 1 := by rw [sl2_mul_inv_val']
      _ = Y := by simp

/-- The full normalizer subgroup `N_{SL₂(ℂ)}(L) = {g ∈ SL₂(ℂ) | ∀ X ∈ L, g X g⁻¹ ∈ L}`
    of a `ℂ`-subspace `L ≤ M₂(ℂ)`. -/
def normalizerSubalgebra (L : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ)) :
    Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ) where
  carrier := { g | ∀ X ∈ L,
    (g : Matrix (Fin 2) (Fin 2) ℂ) * X * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ ∈ L }
  one_mem' := by
    intro X hX
    rw [sl2_coe_inv' 1, inv_one]
    change (1 : Matrix (Fin 2) (Fin 2) ℂ) * X * 1 ∈ L
    simpa using hX
  mul_mem' := by
    intro g h hg hh X hX
    have hmul : ((g * h : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        g.1 * h.1 := rfl
    rw [sl2_coe_inv' (g * h), hmul]
    have hinv : ((g * h)⁻¹).1 = (h⁻¹).1 * (g⁻¹).1 := by
      rw [_root_.mul_inv_rev]; rfl
    rw [hinv]
    have h1 : h.1 * X * (h⁻¹).1 ∈ L := by
      rw [← sl2_coe_inv' h]
      exact hh X hX
    have h2 : g.1 * (h.1 * X * (h⁻¹).1) * (g⁻¹).1 ∈ L := by
      rw [← sl2_coe_inv' g]
      exact hg (h.1 * X * (h⁻¹).1) h1
    simpa [Matrix.mul_assoc] using h2
  inv_mem' := by
    intro g hg
    -- Ad_g restricts to an injective linear endomorphism of finite-dimensional L, hence surjective.
    let f : L →ₗ[ℂ] L :=
      { toFun := fun X => ⟨g.1 * X.1 * (g⁻¹).1, by rw [← sl2_coe_inv' g]; exact hg X.1 X.2⟩
        map_add' := fun X Y => by ext i j; simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c X => by ext i j; simp [Matrix.mul_smul, Matrix.smul_mul] }
    have hf_inj : Function.Injective f := by
      intro X Y hXY
      apply Subtype.ext
      have hval : g.1 * X.1 * (g⁻¹).1 = g.1 * Y.1 * (g⁻¹).1 := congrArg Subtype.val hXY
      calc X.1 = ((g⁻¹).1 * g.1) * X.1 * ((g⁻¹).1 * g.1) := by rw [sl2_inv_mul_val']; simp
        _ = (g⁻¹).1 * (g.1 * X.1 * (g⁻¹).1) * g.1 := by simp only [Matrix.mul_assoc]
        _ = (g⁻¹).1 * (g.1 * Y.1 * (g⁻¹).1) * g.1 := by rw [hval]
        _ = ((g⁻¹).1 * g.1) * Y.1 * ((g⁻¹).1 * g.1) := by simp only [Matrix.mul_assoc]
        _ = Y.1 := by rw [sl2_inv_mul_val']; simp
    have hf_surj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hf_inj
    intro Y hY
    obtain ⟨X, hXY⟩ := hf_surj ⟨Y, hY⟩
    have hval : g.1 * X.1 * (g⁻¹).1 = Y := congrArg Subtype.val hXY
    rw [sl2_coe_inv' g⁻¹, inv_inv]
    have hback : (g⁻¹).1 * Y * g.1 = X.1 := by
      rw [← hval]
      calc (g⁻¹).1 * (g.1 * X.1 * (g⁻¹).1) * g.1
          = ((g⁻¹).1 * g.1) * X.1 * ((g⁻¹).1 * g.1) := by simp only [Matrix.mul_assoc]
        _ = 1 * X.1 * 1 := by rw [sl2_inv_mul_val']
        _ = X.1 := by simp
    rw [hback]
    exact X.2

/-- **Theorem 3b (`sl2C_normalizer_of_2d_subalgebra_is_borel`)**:
    For every 2-dimensional Lie subalgebra `L` of `sl₂(ℂ)`, the full normalizer subgroup
    `normalizerSubalgebra L` in `SL₂(ℂ)` is Borel-conjugate (`IsBorelConjugate`). -/
theorem sl2C_normalizer_of_2d_subalgebra_is_borel
    (L : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    (hTr : ∀ X ∈ L, X.trace = 0)
    (hLie : ∀ X ∈ L, ∀ Y ∈ L, lieBracket X Y ∈ L)
    (hDim : Module.finrank ℂ L = 2) :
    IsBorelConjugate (normalizerSubalgebra L) := by
  obtain ⟨P, hP⟩ := sl2C_2d_is_borel L hTr hLie hDim
  -- L' = P L P⁻¹ equals standardBorel by dimension 2
  let L' : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) := L.map (conjLinearEquiv P).toLinearMap
  have hL'_le : L' ≤ standardBorel := by
    intro Y hY
    rw [Submodule.mem_map] at hY
    obtain ⟨X, hXL, rfl⟩ := hY
    refine ⟨?_, ?_⟩
    · change (P.1 * X * (P⁻¹).1).trace = 0
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, sl2_inv_mul_val', Matrix.one_mul]
      exact hTr X hXL
    · have hPX := hP X hXL
      rw [sl2_coe_inv'] at hPX
      exact hPX
  have hL'_dim : Module.finrank ℂ L' = 2 := by
    rw [LinearEquiv.finrank_map_eq (conjLinearEquiv P) L, hDim]
  have hL'_eq : L' = standardBorel :=
    Submodule.eq_of_le_of_finrank_eq hL'_le (by rw [hL'_dim, standardBorel_finrank])
  refine ⟨P, ?_⟩
  intro g hg
  apply sl2C_2d_normalizer_is_borel (P * g * P⁻¹)
  intro Y hY
  rw [← hL'_eq] at hY ⊢
  rw [Submodule.mem_map] at hY ⊢
  obtain ⟨X, hXL, rfl⟩ := hY
  have hgX : g.1 * X * (g⁻¹).1 ∈ L := by
    rw [← sl2_coe_inv' g]
    exact hg X hXL
  refine ⟨g.1 * X * (g⁻¹).1, hgX, ?_⟩
  change P.1 * (g.1 * X * (g⁻¹).1) * (P⁻¹).1 =
    ((P * g * P⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
      (P.1 * X * (P⁻¹).1) *
      ((P * g * P⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)⁻¹
  rw [sl2_coe_inv']
  have hmul : ((P * g * P⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      P.1 * g.1 * (P⁻¹).1 := rfl
  have hinv : (((P * g * P⁻¹)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      P.1 * (g⁻¹).1 * (P⁻¹).1 := by
    have hgrp : (P * g * P⁻¹)⁻¹ = P * g⁻¹ * P⁻¹ := by group
    rw [hgrp]; rfl
  rw [hmul, hinv]
  calc P.1 * (g.1 * X * (g⁻¹).1) * (P⁻¹).1
      = P.1 * g.1 * 1 * X * 1 * (g⁻¹).1 * (P⁻¹).1 := by simp [Matrix.mul_assoc]
    _ = P.1 * g.1 * ((P⁻¹).1 * P.1) * X * ((P⁻¹).1 * P.1) * (g⁻¹).1 * (P⁻¹).1 := by
          rw [sl2_inv_mul_val']
    _ = (P.1 * g.1 * (P⁻¹).1) * (P.1 * X * (P⁻¹).1) * (P.1 * (g⁻¹).1 * (P⁻¹).1) := by
          simp only [Matrix.mul_assoc]

-- ============================================================================
-- BLOCK 4: Complete Disconnected-Group Kovacic Bridge via Lie Algebra Normalizer
-- ============================================================================

private lemma isBorelConjugate_mono {G H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)}
    (hle : G ≤ H) (hH : IsBorelConjugate H) : IsBorelConjugate G := by
  obtain ⟨P, hP⟩ := hH
  exact ⟨P, fun g hg => hP g (hle hg)⟩

private lemma isDihedralConjugate_mono {G H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)}
    (hle : G ≤ H) (hH : IsDihedralConjugate H) : IsDihedralConjugate G := by
  obtain ⟨P, hP⟩ := hH
  exact ⟨P, fun g hg => hP g (hle hg)⟩

/-- **Theorem 4 (`sl2C_disconnected_normalizer_kovacic_bridge`)**:
    For any subgroup `G ≤ SL₂(ℂ)` (possibly disconnected) that normalizes a proper nonzero
    Lie subalgebra `L` of `sl₂(ℂ)` (`L ≠ ⊥` and `¬ ∀ Y, Y.trace = 0 → Y ∈ L`), `G` is
    either Borel-conjugate or dihedral-conjugate, and therefore solvable (`IsSolvable G`). -/
theorem sl2C_disconnected_normalizer_kovacic_bridge
    (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (L : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    (hTr : ∀ X ∈ L, X.trace = 0)
    (hLie : ∀ X ∈ L, ∀ Y ∈ L, lieBracket X Y ∈ L)
    (hNorm : ∀ g ∈ G, ∀ X ∈ L,
      (g : Matrix (Fin 2) (Fin 2) ℂ) * X * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ ∈ L)
    (hNeBot : L ≠ ⊥)
    (hNeTop : ¬ ∀ Y : Matrix (Fin 2) (Fin 2) ℂ, Y.trace = 0 → Y ∈ L) :
    (IsBorelConjugate G ∨ IsDihedralConjugate G) ∧ IsSolvable G := by
  have hle_sl2 : L ≤ sl2Submodule := fun X hX => hTr X hX
  have hfd_sl2 : FiniteDimensional ℂ sl2Submodule :=
    Module.Finite.equiv sl2EquivFin3.symm
  have hfd_L : FiniteDimensional ℂ L := Submodule.finiteDimensional_of_le hle_sl2
  have hfin_le : Module.finrank ℂ L ≤ 3 := by
    calc Module.finrank ℂ L ≤ Module.finrank ℂ sl2Submodule := Submodule.finrank_mono hle_sl2
      _ = 3 := sl2C_finrank
  have hfin_ne_0 : Module.finrank ℂ L ≠ 0 := by
    intro h0
    exact hNeBot ((Submodule.finrank_eq_zero (S := L)).mp h0)
  have hfin_ne_3 : Module.finrank ℂ L ≠ 3 := by
    intro h3
    have heq : L = sl2Submodule :=
      Submodule.eq_of_le_of_finrank_eq hle_sl2 (by rw [h3, sl2C_finrank])
    exact hNeTop (fun Y hY => by rw [heq]; exact hY)
  have h12 : Module.finrank ℂ L = 1 ∨ Module.finrank ℂ L = 2 := by omega
  have hBD : IsBorelConjugate G ∨ IsDihedralConjugate G := by
    rcases h12 with h1 | h2
    · -- Dimension 1: G ≤ normalizer1D X
      let b : Basis (Fin 1) ℂ L := Module.finBasisOfFinrankEq ℂ L h1
      let X : Matrix (Fin 2) (Fin 2) ℂ := (b 0).1
      have hXL : X ∈ L := (b 0).2
      have hXne : X ≠ 0 := by
        intro hX0
        exact b.ne_zero 0 (Subtype.ext hX0)
      have hSpan : ∀ Y ∈ L, ∃ c : ℂ, Y = c • X := by
        intro Y hYL
        refine ⟨b.repr ⟨Y, hYL⟩ 0, ?_⟩
        have hrep := b.sum_repr ⟨Y, hYL⟩
        have hval := congrArg Subtype.val hrep
        simpa [X] using hval.symm
      have hG_le : G ≤ normalizer1D X := by
        intro g hg
        exact hSpan (g.1 * X * (g.1)⁻¹) (hNorm g hg X hXL)
      have h1d := sl2C_1d_normalizer_borel_or_dihedral (hTr X hXL) hXne
      by_cases hDet : X.det = 0
      · left; exact isBorelConjugate_mono hG_le (h1d.1 hDet)
      · right; exact isDihedralConjugate_mono hG_le (h1d.2 hDet)
    · -- Dimension 2: G ≤ normalizerSubalgebra L
      left
      have hG_le : G ≤ normalizerSubalgebra L := fun g hg => hNorm g hg
      exact isBorelConjugate_mono hG_le
        (sl2C_normalizer_of_2d_subalgebra_is_borel L hTr hLie h2)
  refine ⟨hBD, ?_⟩
  rcases hBD with hB | hD
  · exact borel_is_solvable G hB
  · exact dihedral_is_solvable G hD

-- ============================================================================
-- BLOCK 5: Non-Rationality of ψ(s) = κ₀ exp(2 i α sin s) as a Trigonometric
--          Rational Function P(e^{is}) / Q(e^{is})
-- ============================================================================

private lemma integral_exp_int_mul_I' (r : ℤ) :
    (1 / (2 * Real.pi : ℂ)) * ∫ s in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (r : ℂ) * (s : ℂ)) = if r = 0 then 1 else 0 := by
  split_ifs with hr
  · subst hr
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    field_simp [hpi]
  · have hrC : (r : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hr
    have hIr : Complex.I * (r : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hrC
    let F : ℝ → ℂ := fun s => Complex.exp (Complex.I * (r : ℂ) * (s : ℂ)) / (Complex.I * (r : ℂ))
    have hF : ∀ s ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (Complex.I * (r : ℂ) * (s : ℂ))) s := by
      intro s _
      have hlin : HasDerivAt (fun t : ℝ => Complex.I * (r : ℂ) * (t : ℂ)) (Complex.I * (r : ℂ)) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (Complex.I * (r : ℂ))
      have hexp := (hlin.cexp).div_const (Complex.I * (r : ℂ))
      convert hexp using 1
      field_simp [hIr]
    have hint : IntervalIntegrable (fun s : ℝ => Complex.exp (Complex.I * (r : ℂ) * (s : ℂ)))
        volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    have h2pi : Complex.exp (Complex.I * (r : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : Complex.I * (r : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (r : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp only [F, Complex.ofReal_zero, mul_zero, Complex.exp_zero, h2pi, sub_self, mul_zero]

private lemma factorial_add_ge_mul_pow' (n k : ℕ) :
    (Nat.factorial n : ℝ) * ((n + 1 : ℝ) ^ k) ≤ (Nat.factorial (n + k) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsucc : n + (k + 1) = (n + k) + 1 := by omega
    rw [hsucc, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hle : (n + 1 : ℝ) ≤ ((n + k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + 1 ≤ n + k + 1)
    calc (Nat.factorial n : ℝ) * ((n + 1 : ℝ) ^ k * (n + 1 : ℝ))
        = (n + 1 : ℝ) * ((Nat.factorial n : ℝ) * (n + 1 : ℝ) ^ k) := by ring
      _ ≤ ((n + k + 1 : ℕ) : ℝ) * (Nat.factorial (n + k) : ℝ) := by gcongr

private lemma factorial_succ_ge_two_pow' (m : ℕ) :
    (2 : ℝ) ^ m ≤ (Nat.factorial (m + 1) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    have h2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
    gcongr

/-- Two-sided norm bounds on `besselJNat m (2α)` for `m ≥ 2 α²`:
    `(1/3) * |α|^m / m! ≤ ‖J_m(2α)‖ ≤ (5/3) * |α|^m / m!`. -/
private lemma besselJNat_norm_bounds (α : ℝ) (m : ℕ) (hm : 2 * α ^ 2 ≤ (m : ℝ)) :
    (1 / 3 : ℝ) * (|α| ^ m / (Nat.factorial m : ℝ)) ≤ ‖besselJNat m (2 * α : ℂ)‖ ∧
    ‖besselJNat m (2 * α : ℂ)‖ ≤ (5 / 3 : ℝ) * (|α| ^ m / (Nat.factorial m : ℝ)) := by
  unfold besselJNat
  let t : ℕ → ℂ := fun k =>
    ((-1 : ℂ) ^ k / ((Nat.factorial k : ℂ) * (Nat.factorial (m + k) : ℂ))) *
      ((2 * (α : ℂ)) / 2) ^ (m + 2 * k)
  have ht_simp : ∀ k : ℕ,
      t k = ((-1 : ℂ) ^ k / ((Nat.factorial k : ℂ) * (Nat.factorial (m + k) : ℂ))) *
        (α : ℂ) ^ (m + 2 * k) := by
    intro k; dsimp only [t]; congr 2; ring
  have ht0 : ‖t 0‖ = |α| ^ m / (Nat.factorial m : ℝ) := by
    rw [ht_simp 0]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, add_zero, one_mul, mul_zero,
      norm_mul, norm_div, norm_one, Complex.norm_natCast, norm_pow, Complex.norm_real,
      Real.norm_eq_abs]
    ring
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hratio : α ^ 2 / ((m : ℝ) + 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hm1_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have htail_bound : ∀ k : ℕ, ‖t (k + 1)‖ ≤ ‖t 0‖ * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k) := by
    intro k
    rw [ht_simp (k + 1), ht0, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
        norm_mul, Complex.norm_natCast, Complex.norm_natCast, norm_pow,
        Complex.norm_real, Real.norm_eq_abs]
    have hpow_split : |α| ^ (m + 2 * (k + 1)) = |α| ^ m * (α ^ 2) ^ (k + 1) := by
      rw [pow_add, pow_mul, sq_abs]
    rw [hpow_split]
    have hfac1 : (2 : ℝ) ^ k ≤ (Nat.factorial (k + 1) : ℝ) := factorial_succ_ge_two_pow' k
    have hfac2 : (Nat.factorial m : ℝ) * ((m + 1 : ℝ) ^ (k + 1)) ≤ (Nat.factorial (m + (k + 1)) : ℝ) :=
      factorial_add_ge_mul_pow' m (k + 1)
    have hprod_ge : (2 : ℝ) ^ k * ((Nat.factorial m : ℝ) * ((m + 1 : ℝ) ^ (k + 1))) ≤
        (Nat.factorial (k + 1) : ℝ) * (Nat.factorial (m + (k + 1)) : ℝ) := by gcongr
    have hpos_den : 0 < (2 : ℝ) ^ k * ((Nat.factorial m : ℝ) * ((m + 1 : ℝ) ^ (k + 1))) := by positivity
    calc 1 / ((Nat.factorial (k + 1) : ℝ) * (Nat.factorial (m + (k + 1)) : ℝ)) *
          (|α| ^ m * (α ^ 2) ^ (k + 1))
        ≤ 1 / ((2 : ℝ) ^ k * ((Nat.factorial m : ℝ) * ((m + 1 : ℝ) ^ (k + 1)))) *
          (|α| ^ m * (α ^ 2) ^ (k + 1)) := by gcongr
      _ = (|α| ^ m / (Nat.factorial m : ℝ)) *
          ((α ^ 2 / ((m : ℝ) + 1)) ^ (k + 1) / (2 : ℝ) ^ k) := by
            rw [div_pow]; simp only [one_div, div_eq_mul_inv, mul_inv]; ring
      _ ≤ (|α| ^ m / (Nat.factorial m : ℝ)) * ((1 / 2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ k) := by
            gcongr
      _ = (|α| ^ m / (Nat.factorial m : ℝ)) * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k) := by
            congr 1
            rw [pow_succ', div_pow, one_pow]
            have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
              rw [← mul_pow]; norm_num
            rw [div_pow, one_pow, h4]
            ring
  have hgeom_sum : Summable (fun k : ℕ => ‖t 0‖ * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k)) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left _).mul_left _
  have ht_succ_sum : Summable (fun k : ℕ => t (k + 1)) :=
    Summable.of_norm_bounded hgeom_sum htail_bound
  have ht_sum : Summable t := (summable_nat_add_iff 1).mp ht_succ_sum
  have htail_le : ‖∑' k : ℕ, t (k + 1)‖ ≤ (2 / 3 : ℝ) * ‖t 0‖ := by
    have hgeom_val : (∑' k : ℕ, (1 / 4 : ℝ) ^ k) = 4 / 3 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    calc ‖∑' k : ℕ, t (k + 1)‖
        ≤ ∑' k : ℕ, ‖t (k + 1)‖ := norm_tsum_le_tsum_norm ht_succ_sum.norm
      _ ≤ ∑' k : ℕ, ‖t 0‖ * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k) :=
          Summable.tsum_le_tsum htail_bound ht_succ_sum.norm hgeom_sum
      _ = ‖t 0‖ * ((1 / 2 : ℝ) * ∑' k : ℕ, (1 / 4 : ℝ) ^ k) := by
          rw [tsum_mul_left, tsum_mul_left]
      _ = (2 / 3 : ℝ) * ‖t 0‖ := by rw [hgeom_val]; ring
  have hsplit : (∑' k : ℕ, t k) = t 0 + ∑' k : ℕ, t (k + 1) := ht_sum.tsum_eq_zero_add
  have hgoal_eq : (∑' k : ℕ, ((-1 : ℂ) ^ k / ((Nat.factorial k : ℂ) * (Nat.factorial (m + k) : ℂ))) *
      ((2 * (α : ℂ)) / 2) ^ (m + 2 * k)) = ∑' k : ℕ, t k := rfl
  rw [hgoal_eq, hsplit, ← ht0]
  constructor
  · have htri : ‖t 0‖ ≤ ‖t 0 + ∑' k : ℕ, t (k + 1)‖ + ‖∑' k : ℕ, t (k + 1)‖ := by
      simpa using norm_sub_le (t 0 + ∑' k : ℕ, t (k + 1)) (∑' k : ℕ, t (k + 1))
    linarith
  · have htri : ‖t 0 + ∑' k : ℕ, t (k + 1)‖ ≤ ‖t 0‖ + ‖∑' k : ℕ, t (k + 1)‖ :=
      norm_add_le _ _
    linarith

/-- Direct corollary of `theorem6_infinite_spectral_genus`: `twoParamPsi κ₀ α` is not a
    trigonometric polynomial `P(e^{is})`. -/
theorem twoParam_psi_not_trig_poly (κ₀ α : ℝ) (hκ : κ₀ ≠ 0) (hα : α ≠ 0) :
    ¬ ∃ P : Polynomial ℂ, ∀ s : ℝ,
      twoParamPsi κ₀ α s = P.eval (Complex.exp (Complex.I * (s : ℂ))) := by
  rintro ⟨P, hP⟩
  have hinf := theorem6_infinite_spectral_genus α hα
  obtain ⟨n, hn_mem, hn_gt⟩ := hinf.exists_gt P.natDegree
  rw [Set.mem_setOf_eq] at hn_mem
  have hκC : (κ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have hIntegrand : ∀ s : ℝ,
      Complex.exp (Complex.I * ((2 * (α : ℂ)) * (Real.sin s : ℂ) - (n : ℂ) * (s : ℂ))) =
        (κ₀ : ℂ)⁻¹ * (∑ j ∈ Finset.range (P.natDegree + 1),
          P.coeff j * Complex.exp (Complex.I * (((j : ℤ) - (n : ℤ) : ℤ) : ℂ) * (s : ℂ))) := by
    intro s
    have hps := hP s
    unfold twoParamPsi at hps
    have hexp_eq : Complex.exp (2 * Complex.I * (α : ℂ) * (Real.sin s : ℂ)) =
        (κ₀ : ℂ)⁻¹ * P.eval (Complex.exp (Complex.I * (s : ℂ))) := by
      rw [← hps, inv_mul_cancel_left₀ hκC]
    have hsplit : Complex.exp (Complex.I * ((2 * (α : ℂ)) * (Real.sin s : ℂ) - (n : ℂ) * (s : ℂ))) =
        Complex.exp (2 * Complex.I * (α : ℂ) * (Real.sin s : ℂ)) *
          Complex.exp (-(Complex.I * (n : ℂ) * (s : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hsplit, hexp_eq, Polynomial.eval_eq_sum_range, mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have hzero : (1 / (2 * Real.pi : ℂ)) * ∫ s in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((2 * (α : ℂ)) * (Real.sin s : ℂ) - (n : ℂ) * (s : ℂ))) = 0 := by
    simp_rw [hIntegrand]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum]
    · have hsum0 : ∑ j ∈ Finset.range (P.natDegree + 1),
          ∫ s in (0 : ℝ)..(2 * Real.pi),
            P.coeff j * Complex.exp (Complex.I * (((j : ℤ) - (n : ℤ) : ℤ) : ℂ) * (s : ℂ)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_range] at hj
        rw [intervalIntegral.integral_const_mul]
        have hpi : (1 / (2 * Real.pi : ℂ)) ≠ 0 := by
          have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
            exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
          exact one_div_ne_zero h2pi
        have hint0 := integral_exp_int_mul_I' ((j : ℤ) - (n : ℤ))
        have hne : ((j : ℤ) - (n : ℤ)) ≠ 0 := by omega
        rw [if_neg hne] at hint0
        have hint_eq0 : ∫ s in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * (((j : ℤ) - (n : ℤ) : ℤ) : ℂ) * (s : ℂ)) = 0 :=
          (mul_eq_zero.mp hint0).resolve_left hpi
        rw [hint_eq0, mul_zero]
      rw [hsum0, mul_zero, mul_zero]
    · intro j _
      exact (by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
  exact hn_mem hzero

/-- **Theorem 5 (`twoParam_psi_not_trig_rational`)**:
    For every `κ₀ ≠ 0` and `α ≠ 0`, `ψ(s) = κ₀ exp(2 i α sin s)` is not equal to any
    trigonometric rational function `P(e^{is}) / Q(e^{is})` with `Q(e^{is}) ≠ 0` on `ℝ`. -/
theorem twoParam_psi_not_trig_rational (κ₀ α : ℝ) (hκ : κ₀ ≠ 0) (hα : α ≠ 0) :
    ¬ ∃ (P Q : Polynomial ℂ),
      (∀ s : ℝ, Q.eval (Complex.exp (Complex.I * (s : ℂ))) ≠ 0) ∧
      (∀ s : ℝ, twoParamPsi κ₀ α s =
        P.eval (Complex.exp (Complex.I * (s : ℂ))) /
        Q.eval (Complex.exp (Complex.I * (s : ℂ)))) := by
  rintro ⟨P, Q, hQ_ne, hEq⟩
  have hQ_poly_ne : Q ≠ 0 := by
    intro h0
    have := hQ_ne 0
    rw [h0, Polynomial.eval_zero] at this
    exact this rfl
  let d : ℕ := Q.natDegree
  have hqd_ne : Q.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_poly_ne
  have hqd_pos : 0 < ‖Q.coeff d‖ := norm_pos_iff.mpr hqd_ne
  have hκC : (κ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  -- Cleared denominator identity: exp(2 i α sin s) * Q(e^{is}) = κ₀⁻¹ * P(e^{is})
  have hClear : ∀ s : ℝ,
      Complex.exp (2 * Complex.I * (α : ℂ) * (Real.sin s : ℂ)) *
        Q.eval (Complex.exp (Complex.I * (s : ℂ))) =
      (κ₀ : ℂ)⁻¹ * P.eval (Complex.exp (Complex.I * (s : ℂ))) := by
    intro s
    have hs := hEq s
    unfold twoParamPsi at hs
    have hmul : (κ₀ : ℂ) * Complex.exp (2 * Complex.I * (α : ℂ) * (Real.sin s : ℂ)) *
        Q.eval (Complex.exp (Complex.I * (s : ℂ))) =
        P.eval (Complex.exp (Complex.I * (s : ℂ))) := by
      rw [hs, div_mul_cancel₀ _ (hQ_ne s)]
    calc Complex.exp (2 * Complex.I * (α : ℂ) * (Real.sin s : ℂ)) *
          Q.eval (Complex.exp (Complex.I * (s : ℂ)))
        = (κ₀ : ℂ)⁻¹ * ((κ₀ : ℂ) * Complex.exp (2 * Complex.I * (α : ℂ) * (Real.sin s : ℂ)) *
          Q.eval (Complex.exp (Complex.I * (s : ℂ)))) := by
            rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hκC, one_mul]
      _ = (κ₀ : ℂ)⁻¹ * P.eval (Complex.exp (Complex.I * (s : ℂ))) := by rw [hmul]
  -- For any n > P.natDegree, the (n + d)-th Fourier coefficient gives the Bessel recurrence = 0
  have hBesselSum : ∀ n : ℕ, P.natDegree < n + d →
      ∑ j ∈ Finset.range (d + 1), Q.coeff j * besselJNat (n + d - j) (2 * α : ℂ) = 0 := by
    intro n hnd
    have hLHS :
        (1 / (2 * Real.pi : ℂ)) * ∫ s in (0 : ℝ)..(2 * Real.pi),
          (Complex.exp (2 * Complex.I * (α : ℂ) * (Real.sin s : ℂ)) *
            Q.eval (Complex.exp (Complex.I * (s : ℂ)))) *
            Complex.exp (-(Complex.I * ((n + d : ℕ) : ℂ) * (s : ℂ))) =
        ∑ j ∈ Finset.range (d + 1), Q.coeff j * besselJNat (n + d - j) (2 * α : ℂ) := by
      have hrew : ∀ s : ℝ,
          (Complex.exp (2 * Complex.I * (α : ℂ) * (Real.sin s : ℂ)) *
            Q.eval (Complex.exp (Complex.I * (s : ℂ)))) *
            Complex.exp (-(Complex.I * ((n + d : ℕ) : ℂ) * (s : ℂ))) =
          ∑ j ∈ Finset.range (d + 1),
            Q.coeff j * Complex.exp (Complex.I *
              ((2 * (α : ℂ)) * (Real.sin s : ℂ) - ((n + d - j : ℕ) : ℂ) * (s : ℂ))) := by
        intro s
        rw [Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        have hle : j ≤ n + d := by omega
        rw [← Complex.exp_nat_mul]
        have hmul_comm :
            Complex.exp (2 * Complex.I * (α : ℂ) * (Real.sin s : ℂ)) *
              (Q.coeff j * Complex.exp ((j : ℂ) * (Complex.I * (s : ℂ)))) *
              Complex.exp (-(Complex.I * ((n + d : ℕ) : ℂ) * (s : ℂ))) =
            Q.coeff j * (Complex.exp (2 * Complex.I * (α : ℂ) * (Real.sin s : ℂ)) *
              Complex.exp ((j : ℂ) * (Complex.I * (s : ℂ))) *
              Complex.exp (-(Complex.I * ((n + d : ℕ) : ℂ) * (s : ℂ)))) := by ring
        rw [hmul_comm, ← Complex.exp_add, ← Complex.exp_add]
        congr 2
        have hsub_cast : ((n + d - j : ℕ) : ℂ) = ((n + d : ℕ) : ℂ) - (j : ℂ) := by
          rw [Nat.cast_sub hle]
        rw [hsub_cast]
        ring
      simp_rw [hrew]
      rw [intervalIntegral.integral_finset_sum]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (1 / (2 * Real.pi : ℂ)),
            mul_assoc, ← besselJNat_eq_fourier_coeff (n + d - j) (2 * α : ℂ)]
      · intro j _
        exact (by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
    have hRHS :
        (1 / (2 * Real.pi : ℂ)) * ∫ s in (0 : ℝ)..(2 * Real.pi),
          ((κ₀ : ℂ)⁻¹ * P.eval (Complex.exp (Complex.I * (s : ℂ)))) *
            Complex.exp (-(Complex.I * ((n + d : ℕ) : ℂ) * (s : ℂ))) = 0 := by
      have hrew : ∀ s : ℝ,
          ((κ₀ : ℂ)⁻¹ * P.eval (Complex.exp (Complex.I * (s : ℂ)))) *
            Complex.exp (-(Complex.I * ((n + d : ℕ) : ℂ) * (s : ℂ))) =
          (κ₀ : ℂ)⁻¹ * ∑ j ∈ Finset.range (P.natDegree + 1),
            P.coeff j * Complex.exp (Complex.I * (((j : ℤ) - ((n + d : ℕ) : ℤ) : ℤ) : ℂ) * (s : ℂ)) := by
        intro s
        rw [Polynomial.eval_eq_sum_range, mul_assoc, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast; ring
      simp_rw [hrew]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum]
      · have hsum0 : ∑ j ∈ Finset.range (P.natDegree + 1),
            ∫ s in (0 : ℝ)..(2 * Real.pi),
              P.coeff j * Complex.exp (Complex.I * (((j : ℤ) - ((n + d : ℕ) : ℤ) : ℤ) : ℂ) * (s : ℂ)) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [Finset.mem_range] at hj
          rw [intervalIntegral.integral_const_mul]
          have hpi : (1 / (2 * Real.pi : ℂ)) ≠ 0 := by
            have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
              exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
            exact one_div_ne_zero h2pi
          have hint0 := integral_exp_int_mul_I' ((j : ℤ) - ((n + d : ℕ) : ℤ))
          have hne : ((j : ℤ) - ((n + d : ℕ) : ℤ)) ≠ 0 := by omega
          rw [if_neg hne] at hint0
          have hint_eq0 : ∫ s in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (Complex.I * (((j : ℤ) - ((n + d : ℕ) : ℤ) : ℤ) : ℂ) * (s : ℂ)) = 0 :=
            (mul_eq_zero.mp hint0).resolve_left hpi
          rw [hint_eq0, mul_zero]
        rw [hsum0, mul_zero, mul_zero]
      · intro j _
        exact (by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
    rw [← hLHS]
    simp_rw [hClear]
    exact hRHS
  -- Choose n sufficiently large so the leading mode j = d strictly dominates all j < d
  let M : ℝ := ∑ j ∈ Finset.range d, ‖Q.coeff j‖
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  let n : ℕ := max (max (Nat.ceil (2 * α ^ 2)) (P.natDegree + 1))
                   (max (Nat.ceil |α|) (Nat.ceil (5 * M * |α| / ‖Q.coeff d‖) + 1))
  have hn_bessel : 2 * α ^ 2 ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hn_deg : P.natDegree < n + d := by
    have h1 : P.natDegree + 1 ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
    omega
  have hn_alpha : |α| ≤ (n : ℝ) + 1 := by
    have h1 : |α| ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _)))
    linarith
  have hn_dom : 5 * M * |α| / ‖Q.coeff d‖ < (n : ℝ) + 1 := by
    have h1 : Nat.ceil (5 * M * |α| / ‖Q.coeff d‖) + 1 ≤ n :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : 5 * M * |α| / ‖Q.coeff d‖ ≤ (Nat.ceil (5 * M * |α| / ‖Q.coeff d‖) : ℝ) :=
      Nat.le_ceil _
    have h3 : (Nat.ceil (5 * M * |α| / ‖Q.coeff d‖) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast h1
    linarith
  have hsum_zero := hBesselSum n hn_deg
  rw [Finset.sum_range_succ, Nat.add_sub_cancel] at hsum_zero
  have hlead_eq : Q.coeff d * besselJNat n (2 * α : ℂ) =
      -(∑ j ∈ Finset.range d, Q.coeff j * besselJNat (n + d - j) (2 * α : ℂ)) :=
    eq_neg_of_add_eq_zero_right hsum_zero
  have hlead_le : ‖Q.coeff d‖ * ‖besselJNat n (2 * α : ℂ)‖ ≤
      ∑ j ∈ Finset.range d, ‖Q.coeff j‖ * ‖besselJNat (n + d - j) (2 * α : ℂ)‖ := by
    calc ‖Q.coeff d‖ * ‖besselJNat n (2 * α : ℂ)‖
        = ‖Q.coeff d * besselJNat n (2 * α : ℂ)‖ := (norm_mul _ _).symm
      _ = ‖∑ j ∈ Finset.range d, Q.coeff j * besselJNat (n + d - j) (2 * α : ℂ)‖ := by
            rw [hlead_eq, norm_neg]
      _ ≤ ∑ j ∈ Finset.range d, ‖Q.coeff j * besselJNat (n + d - j) (2 * α : ℂ)‖ :=
            norm_sum_le _ _
      _ = ∑ j ∈ Finset.range d, ‖Q.coeff j‖ * ‖besselJNat (n + d - j) (2 * α : ℂ)‖ := by
            simp_rw [norm_mul]
  -- Lower bound on LHS
  have hLHS_ge : (1 / 3 : ℝ) * ‖Q.coeff d‖ * (|α| ^ n / (Nat.factorial n : ℝ)) ≤
      ‖Q.coeff d‖ * ‖besselJNat n (2 * α : ℂ)‖ := by
    have hb := (besselJNat_norm_bounds α n hn_bessel).1
    have := mul_le_mul_of_nonneg_left hb (norm_nonneg (Q.coeff d))
    linarith
  -- Upper bound on each tail term j < d
  have hTail_le : ∑ j ∈ Finset.range d, ‖Q.coeff j‖ * ‖besselJNat (n + d - j) (2 * α : ℂ)‖ ≤
      (5 / 3 : ℝ) * M * (|α| ^ n / (Nat.factorial n : ℝ)) * (|α| / ((n : ℝ) + 1)) := by
    have hterm : ∀ j ∈ Finset.range d,
        ‖Q.coeff j‖ * ‖besselJNat (n + d - j) (2 * α : ℂ)‖ ≤
        ‖Q.coeff j‖ * ((5 / 3 : ℝ) * ((|α| ^ n / (Nat.factorial n : ℝ)) * (|α| / ((n : ℝ) + 1)))) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hm_ge : 2 * α ^ 2 ≤ ((n + d - j : ℕ) : ℝ) := by
        have hle_nat : n ≤ n + d - j := by omega
        exact le_trans hn_bessel (Nat.cast_le.mpr hle_nat)
      have hb := (besselJNat_norm_bounds α (n + d - j) hm_ge).2
      -- Compare |α|^{n + k} / (n + k)! with (|α|^n / n!) * (|α| / (n + 1)) for k = d - j ≥ 1
      let k : ℕ := d - j
      have hk_pos : 1 ≤ k := by omega
      have hidx : n + d - j = n + k := by omega
      rw [hidx] at hb ⊢
      have hfac := factorial_add_ge_mul_pow' n k
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hratio_le_one : |α| / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hn1_pos]; exact hn_alpha
      have hpow_le : (|α| / ((n : ℝ) + 1)) ^ k ≤ |α| / ((n : ℝ) + 1) := by
        obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' hk_pos
        rw [hk', pow_add, pow_one]
        have hle1 : (|α| / ((n : ℝ) + 1)) ^ k' ≤ 1 := pow_le_one₀ (by positivity) hratio_le_one
        calc (|α| / ((n : ℝ) + 1)) ^ k' * (|α| / ((n : ℝ) + 1))
            ≤ 1 * (|α| / ((n : ℝ) + 1)) := by gcongr
          _ = |α| / ((n : ℝ) + 1) := one_mul _
      have hfrac_le : |α| ^ (n + k) / (Nat.factorial (n + k) : ℝ) ≤
          (|α| ^ n / (Nat.factorial n : ℝ)) * (|α| / ((n : ℝ) + 1)) := by
        have hfn_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
        have hden_pos : (0 : ℝ) < (Nat.factorial n : ℝ) * ((n + 1 : ℝ) ^ k) := by positivity
        calc |α| ^ (n + k) / (Nat.factorial (n + k) : ℝ)
            ≤ |α| ^ (n + k) / ((Nat.factorial n : ℝ) * ((n + 1 : ℝ) ^ k)) := by gcongr
          _ = (|α| ^ n / (Nat.factorial n : ℝ)) * (|α| / ((n : ℝ) + 1)) ^ k := by
                rw [pow_add, div_pow]; ring
          _ ≤ (|α| ^ n / (Nat.factorial n : ℝ)) * (|α| / ((n : ℝ) + 1)) := by gcongr
      have hb' : ‖besselJNat (n + k) (2 * α : ℂ)‖ ≤
          (5 / 3 : ℝ) * ((|α| ^ n / (Nat.factorial n : ℝ)) * (|α| / ((n : ℝ) + 1))) :=
        le_trans hb (by gcongr)
      exact mul_le_mul_of_nonneg_left hb' (norm_nonneg (Q.coeff j))
    calc ∑ j ∈ Finset.range d, ‖Q.coeff j‖ * ‖besselJNat (n + d - j) (2 * α : ℂ)‖
        ≤ ∑ j ∈ Finset.range d,
            ‖Q.coeff j‖ * ((5 / 3 : ℝ) * ((|α| ^ n / (Nat.factorial n : ℝ)) * (|α| / ((n : ℝ) + 1)))) :=
          Finset.sum_le_sum hterm
      _ = M * ((5 / 3 : ℝ) * ((|α| ^ n / (Nat.factorial n : ℝ)) * (|α| / ((n : ℝ) + 1)))) := by
          rw [← Finset.sum_mul]
      _ = (5 / 3 : ℝ) * M * (|α| ^ n / (Nat.factorial n : ℝ)) * (|α| / ((n : ℝ) + 1)) := by ring
  -- Combine bounds and cancel |α|^n / n! > 0
  have hcomb : (1 / 3 : ℝ) * ‖Q.coeff d‖ * (|α| ^ n / (Nat.factorial n : ℝ)) ≤
      (5 / 3 : ℝ) * M * (|α| ^ n / (Nat.factorial n : ℝ)) * (|α| / ((n : ℝ) + 1)) :=
    le_trans hLHS_ge (le_trans hlead_le hTail_le)
  have hscale_pos : 0 < |α| ^ n / (Nat.factorial n : ℝ) := by positivity
  have hcancel : (1 / 3 : ℝ) * ‖Q.coeff d‖ ≤ (5 / 3 : ℝ) * M * (|α| / ((n : ℝ) + 1)) := by
    nlinarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmul_n1 : ‖Q.coeff d‖ * ((n : ℝ) + 1) ≤ 5 * M * |α| := by
    have h1 := mul_le_mul_of_nonneg_right hcancel (le_of_lt hn1_pos)
    have h2 : (5 / 3 : ℝ) * M * (|α| / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = (5 / 3 : ℝ) * M * |α| := by
      field_simp [ne_of_gt hn1_pos]; ring
    rw [h2] at h1
    linarith
  have hstrict : 5 * M * |α| < ‖Q.coeff d‖ * ((n : ℝ) + 1) := by
    have := (div_lt_iff₀ hqd_pos).mp hn_dom
    linarith
  linarith

-- ============================================================================
-- AXIOM CERTIFICATION (strictly [propext, Classical.choice, Quot.sound])
-- ============================================================================


end

end DG26.ProofCategoryBPicardVessiotExistence
