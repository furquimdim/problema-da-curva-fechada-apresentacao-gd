import TheoremStatements
import Proof_T3_SpinorODE
import Proof_T3_Equiv
import Proof_T4_Analytic
import Proof_T4_Locus
import Proof_FormalBridges_SE3
import Proof_Theorem6_Residual
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Category A Formal Proofs (Part 2): Analytic-Geometric Blocks (DG-26)

Formalizes four Category A analytic-geometric blocks in Lean 4 + Mathlib v4.21.0
against the immutable `TheoremStatements.lean` (`Statements/`), with zero `sorry`, zero `admit`,
zero custom `axiom`, zero `grind`, and zero `native_decide`:

1. **GAP-F11 (`floquetTrace_jointly_differentiable`):** Joint holomorphy of
   `(κ₀, α) ↦ floquetTrace κ₀ α` on `ℂ × ℂ`, proved directly via a self-contained
   Osgood lemma (separate holomorphy + local boundedness + Cauchy estimates + MVT).
2. **GAP-F10 (Formal Witnesses N1, N3, C2):**
   - **N1 (Semicircle `L = π`, `κ ≡ 1, τ ≡ 0`):** fails both `TangentClosed` and
     `PositionClosed`, hence `¬ IsClosedCurveInR3 Real.pi semicircleData`.
   - **N3 (Circular Helix `κ ≡ 1, τ ≡ 1, L = √2 π`):** explicit Frenet solution
     satisfying `FrameClosed` (Level 2) while failing `PositionClosed` (Level 3),
     proving strict separation between Level 2 and Level 3 closure.
   - **C2 (Trigonometric Saddle `γ(t) = (cos t, sin t, 1/2 cos 2t)`):** `C^∞`,
     `2π`-periodic, regular (`‖deriv γ t‖ ≠ 0`), and strictly non-planar.
3. **Theorem 6b (`twoParamDisp_y_eq_zero_on_Delta_two`):** Exact SE(3)
   symmetry reduction on the `Δ(κ₀, α) = 2` branch (`(twoParamB κ₀ α π).re = 0`),
   proving `(twoParamDisp κ₀ α) 1 = 0` identically.
4. **GAP-F05 (`bishop_frame_exists_of_frenet`, `bishop_solution_exists_of_smooth`,
   `parallel_transport_preserves_orthonormality`):** Existence of Bishop frames from
   Frenet frames and from smooth Bishop data, plus exact preservation of
   orthonormality under parallel transport `U' = -⟨U, T'⟩ T`.
-/

namespace DG26.ProofCategoryAPart2

open DG26.TheoremStatements
open DG26.ProofT3SpinorODE
open DG26.ProofT3Equiv
open DG26.ProofT4Analytic
open DG26.ProofT4Locus
open DG26.ProofFormalBridgesSE3
open DG26.ProofTheorem6Residual
open MeasureTheory Matrix

-- ============================================================================
-- BLOCK 1: GAP-F11 — Joint Holomorphy of `floquetTrace` on `ℂ × ℂ`
-- ============================================================================

/-- Self-contained Osgood Lemma on `ℂ × ℂ`: any separately entire, locally bounded
    function `f : ℂ × ℂ → ℂ` is jointly holomorphic (`Differentiable ℂ f`),
    proved via 1D Cauchy estimates (`norm_deriv_le_of_forall_mem_sphere_norm_le`)
    and the Mean Value Theorem on convex balls. -/
theorem osgood_differentiable_prod (f : ℂ × ℂ → ℂ)
    (h1 : ∀ α : ℂ, Differentiable ℂ (fun κ : ℂ => f (κ, α)))
    (h2 : ∀ κ : ℂ, Differentiable ℂ (fun α : ℂ => f (κ, α)))
    (hloc : ∀ p₀ : ℂ × ℂ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ κ α : ℂ, ‖κ - p₀.1‖ ≤ 2 → ‖α - p₀.2‖ ≤ 2 → ‖f (κ, α)‖ ≤ M) :
    Differentiable ℂ f := by
  intro p₀
  rcases p₀ with ⟨κ₀, α₀⟩
  obtain ⟨M, hM_nonneg, hM⟩ := hloc (κ₀, α₀)
  have h1_deriv : ∀ α : ℂ, Differentiable ℂ (fun w : ℂ => deriv (fun u : ℂ => f (u, α)) w) :=
    fun α => differentiableOn_univ.mp ((h1 α).differentiableOn.deriv isOpen_univ)
  -- Step 1: Uniform bound `‖∂_κ f(z, α)‖ ≤ M` for `‖z - κ₀‖ ≤ 1`, `‖α - α₀‖ ≤ 1`.
  have hdk_bound : ∀ α z : ℂ, ‖α - α₀‖ ≤ 1 → ‖z - κ₀‖ ≤ 1 →
      ‖deriv (fun w : ℂ => f (w, α)) z‖ ≤ M := by
    intro α z hα hz
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 1) (C := M)
      zero_lt_one (h1 α).diffContOnCl (fun w hw => by
        rw [Metric.mem_sphere, dist_eq_norm] at hw
        have hw2 : ‖w - κ₀‖ ≤ 2 := by
          calc ‖w - κ₀‖ = ‖(w - z) + (z - κ₀)‖ := by ring_nf
            _ ≤ ‖w - z‖ + ‖z - κ₀‖ := norm_add_le _ _
            _ ≤ 1 + 1 := by linarith
            _ = 2 := by norm_num
        have hα2 : ‖α - α₀‖ ≤ 2 := by linarith
        exact hM w α hw2 hα2)
    simpa using hcauchy
  -- Step 2: Uniform bound `‖∂_κ² f(z, α)‖ ≤ 2 M` for `‖z - κ₀‖ ≤ 1/2`, `‖α - α₀‖ ≤ 1`.
  have hdk2_bound : ∀ α z : ℂ, ‖α - α₀‖ ≤ 1 → ‖z - κ₀‖ ≤ 1 / 2 →
      ‖deriv (fun w : ℂ => deriv (fun u : ℂ => f (u, α)) w) z‖ ≤ 2 * M := by
    intro α z hα hz
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (c := z) (R := (1 / 2 : ℝ)) (C := M) (by norm_num) (h1_deriv α).diffContOnCl (fun w hw => by
        rw [Metric.mem_sphere, dist_eq_norm] at hw
        have hw1 : ‖w - κ₀‖ ≤ 1 := by
          calc ‖w - κ₀‖ = ‖(w - z) + (z - κ₀)‖ := by ring_nf
            _ ≤ ‖w - z‖ + ‖z - κ₀‖ := norm_add_le _ _
            _ ≤ 1 / 2 + 1 / 2 := by linarith
            _ = 1 := by norm_num
        exact hdk_bound α w hα hw1)
    have hdiv : M / (1 / 2 : ℝ) = 2 * M := by ring
    rwa [hdiv] at hcauchy
  -- Step 3: Uniform quadratic remainder in `κ`:
  -- `‖f(κ₀ + h, α) - f(κ₀, α) - ∂_κ f(κ₀, α) * h‖ ≤ 2 M * ‖h‖²` for `‖h‖ ≤ 1/2`, `‖α - α₀‖ ≤ 1`.
  have hrem_k : ∀ α h : ℂ, ‖α - α₀‖ ≤ 1 → ‖h‖ ≤ 1 / 2 →
      ‖f (κ₀ + h, α) - f (κ₀, α) - deriv (fun w : ℂ => f (w, α)) κ₀ * h‖ ≤ 2 * M * ‖h‖ ^ 2 := by
    intro α h hα hh
    let g : ℂ → ℂ := fun w => f (w, α)
    let g' : ℂ → ℂ := deriv g
    let φ : ℂ → ℂ := fun w => g w - g' κ₀ * w
    have hg'_lip : ∀ w ∈ Metric.closedBall κ₀ (1 / 2), ‖g' w - g' κ₀‖ ≤ 2 * M * ‖w - κ₀‖ := by
      intro w hw
      have hconv : Convex ℝ (Metric.closedBall κ₀ (1 / 2)) := convex_closedBall κ₀ (1 / 2)
      have hbound : ∀ x ∈ Metric.closedBall κ₀ (1 / 2), ‖deriv g' x‖ ≤ 2 * M := by
        intro x hx
        rw [Metric.mem_closedBall, dist_eq_norm] at hx
        exact hdk2_bound α x hα hx
      exact hconv.norm_image_sub_le_of_norm_deriv_le
        (fun x _ => (h1_deriv α) x) hbound
        (Metric.mem_closedBall_self (by norm_num)) hw
    have hφ_diff : ∀ x : ℂ, HasDerivAt φ (g' x - g' κ₀) x := by
      intro x
      have hgx : HasDerivAt g (g' x) x := ((h1 α) x).hasDerivAt
      have hlin : HasDerivAt (fun w : ℂ => g' κ₀ * w) (g' κ₀) x := by
        simpa using (hasDerivAt_id x).const_mul (g' κ₀)
      exact hgx.sub hlin
    have hφ_bound : ∀ x ∈ Metric.closedBall κ₀ ‖h‖, ‖deriv φ x‖ ≤ 2 * M * ‖h‖ := by
      intro x hx
      rw [(hφ_diff x).deriv]
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      have hx_half : x ∈ Metric.closedBall κ₀ (1 / 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        linarith
      calc ‖g' x - g' κ₀‖ ≤ 2 * M * ‖x - κ₀‖ := hg'_lip x hx_half
        _ ≤ 2 * M * ‖h‖ := by gcongr
    have hkh_mem : κ₀ + h ∈ Metric.closedBall κ₀ ‖h‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    have hmvt_φ := (convex_closedBall κ₀ ‖h‖).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (hφ_diff x).differentiableAt) hφ_bound
      (Metric.mem_closedBall_self (norm_nonneg h)) hkh_mem
    have hrew : φ (κ₀ + h) - φ κ₀ = f (κ₀ + h, α) - f (κ₀, α) - g' κ₀ * h := by
      simp only [φ, g]; ring
    have hsub : (κ₀ + h) - κ₀ = h := by ring
    rw [hrew, hsub] at hmvt_φ
    calc ‖f (κ₀ + h, α) - f (κ₀, α) - g' κ₀ * h‖
        ≤ 2 * M * ‖h‖ * ‖h‖ := hmvt_φ
      _ = 2 * M * ‖h‖ ^ 2 := by ring
  -- Step 4: Lipschitz continuity of `α ↦ ∂_κ f(κ₀, α)` at `α₀`:
  -- `‖∂_κ f(κ₀, α) - ∂_κ f(κ₀, α₀)‖ ≤ M * ‖α - α₀‖` for `‖α - α₀‖ ≤ 1`.
  have hdk_lip_alpha : ∀ α : ℂ, ‖α - α₀‖ ≤ 1 →
      ‖deriv (fun w : ℂ => f (w, α)) κ₀ - deriv (fun w : ℂ => f (w, α₀)) κ₀‖ ≤ M * ‖α - α₀‖ := by
    intro α hα
    have hdiff_sub : Differentiable ℂ (fun w : ℂ => f (w, α) - f (w, α₀)) :=
      (h1 α).sub (h1 α₀)
    have hderiv_sub : deriv (fun w : ℂ => f (w, α) - f (w, α₀)) κ₀ =
        deriv (fun w : ℂ => f (w, α)) κ₀ - deriv (fun w : ℂ => f (w, α₀)) κ₀ :=
      deriv_sub ((h1 α) κ₀) ((h1 α₀) κ₀)
    rw [← hderiv_sub]
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (c := κ₀) (R := 1) (C := M * ‖α - α₀‖) zero_lt_one hdiff_sub.diffContOnCl (fun w hw => by
        rw [Metric.mem_sphere, dist_eq_norm] at hw
        have hda_bound : ∀ β ∈ Metric.closedBall α₀ 1,
            ‖deriv (fun u : ℂ => f (w, u)) β‖ ≤ M := by
          intro β hβ
          rw [Metric.mem_closedBall, dist_eq_norm] at hβ
          have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
            (c := β) (R := 1) (C := M) zero_lt_one (h2 w).diffContOnCl (fun u hu => by
              rw [Metric.mem_sphere, dist_eq_norm] at hu
              have hw2 : ‖w - κ₀‖ ≤ 2 := by linarith
              have hu2 : ‖u - α₀‖ ≤ 2 := by
                calc ‖u - α₀‖ = ‖(u - β) + (β - α₀)‖ := by ring_nf
                  _ ≤ ‖u - β‖ + ‖β - α₀‖ := norm_add_le _ _
                  _ ≤ 1 + 1 := by linarith
                  _ = 2 := by norm_num
              exact hM w u hw2 hu2)
          simpa using hc
        exact (convex_closedBall α₀ 1).norm_image_sub_le_of_norm_deriv_le
          (fun β _ => (h2 w) β) hda_bound
          (Metric.mem_closedBall_self zero_le_one)
          (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hα))
    simpa using hcauchy
  -- Step 5: Assemble the Fréchet derivative `L(h, k) = ∂_κ f(κ₀, α₀) * h + ∂_α f(κ₀, α₀) * k`.
  let dκ : ℂ := deriv (fun w : ℂ => f (w, α₀)) κ₀
  let dα : ℂ := deriv (fun u : ℂ => f (κ₀, u)) α₀
  let L : (ℂ × ℂ) →L[ℂ] ℂ :=
    dκ • ContinuousLinearMap.fst ℂ ℂ ℂ + dα • ContinuousLinearMap.snd ℂ ℂ ℂ
  have hFDeriv : HasFDerivAt f L (κ₀, α₀) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hα_littleO : (fun k : ℂ => f (κ₀, α₀ + k) - f (κ₀, α₀) - dα * k) =o[nhds 0] id := by
      have hd := ((h2 κ₀) α₀).hasDerivAt
      rw [hasDerivAt_iff_isLittleO_nhds_zero] at hd
      simpa [dα, smul_eq_mul, mul_comm] using hd
    rw [Asymptotics.isLittleO_iff] at hα_littleO
    have hα_ev := hα_littleO (half_pos hc)
    rw [Metric.eventually_nhds_iff] at hα_ev ⊢
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hα_ev
    let δ : ℝ := min (min δ₁ (1 / 2)) (c / (2 * (3 * M + 1)))
    have hδ_pos : 0 < δ := by
      have h1 : 0 < min δ₁ (1 / 2 : ℝ) := lt_min hδ₁_pos (by norm_num)
      have h2 : 0 < c / (2 * (3 * M + 1)) := div_pos hc (by linarith)
      exact lt_min h1 h2
    refine ⟨δ, hδ_pos, fun q hq => ?_⟩
    rcases q with ⟨h, k⟩
    rw [dist_zero_right] at hq
    have hh_le : ‖h‖ ≤ ‖(h, k)‖ := le_max_left _ _
    have hk_le : ‖k‖ ≤ ‖(h, k)‖ := le_max_right _ _
    have hδ_le_δ1 : δ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδ_le_half : δ ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδ_le_c : δ ≤ c / (2 * (3 * M + 1)) := min_le_right _ _
    have hh_half : ‖h‖ ≤ 1 / 2 := le_trans hh_le (le_trans (le_of_lt hq) hδ_le_half)
    have hk_one : ‖k‖ ≤ 1 := by linarith [hk_le, hq, hδ_le_half]
    have hk_lt_δ1 : dist k 0 < δ₁ := by
      rw [dist_zero_right]
      exact lt_of_le_of_lt hk_le (lt_of_lt_of_le hq hδ_le_δ1)
    have h3 : ‖f (κ₀, α₀ + k) - f (κ₀, α₀) - dα * k‖ ≤ c / 2 * ‖k‖ := by
      simpa using hδ₁ hk_lt_δ1
    have h1_est : ‖f (κ₀ + h, α₀ + k) - f (κ₀, α₀ + k) -
        deriv (fun w : ℂ => f (w, α₀ + k)) κ₀ * h‖ ≤ 2 * M * ‖h‖ ^ 2 :=
      hrem_k (α₀ + k) h (by simpa using hk_one) hh_half
    have h2_est : ‖(deriv (fun w : ℂ => f (w, α₀ + k)) κ₀ - dκ) * h‖ ≤ M * ‖k‖ * ‖h‖ := by
      rw [norm_mul]
      have hlip := hdk_lip_alpha (α₀ + k) (by simpa using hk_one)
      have hlip' : ‖deriv (fun w : ℂ => f (w, α₀ + k)) κ₀ - dκ‖ ≤ M * ‖k‖ := by
        simpa [dκ] using hlip
      exact mul_le_mul_of_nonneg_right hlip' (norm_nonneg h)
    have hsplit : f ((κ₀, α₀) + (h, k)) - f (κ₀, α₀) - L (h, k) =
        (f (κ₀ + h, α₀ + k) - f (κ₀, α₀ + k) - deriv (fun w : ℂ => f (w, α₀ + k)) κ₀ * h) +
        ((deriv (fun w : ℂ => f (w, α₀ + k)) κ₀ - dκ) * h) +
        (f (κ₀, α₀ + k) - f (κ₀, α₀) - dα * k) := by
      simp only [Prod.mk_add_mk, L, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
    rw [hsplit]
    have hquad : 2 * M * ‖h‖ ^ 2 + M * ‖k‖ * ‖h‖ ≤ (3 * M + 1) * ‖(h, k)‖ ^ 2 := by
      have h1q : ‖h‖ ^ 2 ≤ ‖(h, k)‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg h, norm_nonneg (h, k)]) hh_le
      have h2q : ‖k‖ * ‖h‖ ≤ ‖(h, k)‖ ^ 2 := by
        calc ‖k‖ * ‖h‖ ≤ ‖(h, k)‖ * ‖(h, k)‖ :=
              mul_le_mul hk_le hh_le (norm_nonneg h) (norm_nonneg (h, k))
          _ = ‖(h, k)‖ ^ 2 := (sq _).symm
      nlinarith [sq_nonneg ‖(h, k)‖]
    have hquad_c : (3 * M + 1) * ‖(h, k)‖ ^ 2 ≤ c / 2 * ‖(h, k)‖ := by
      have hpos : 0 < 2 * (3 * M + 1) := by linarith
      have hmul : ‖(h, k)‖ * (2 * (3 * M + 1)) ≤ c := by
        have hlt : ‖(h, k)‖ ≤ c / (2 * (3 * M + 1)) := le_trans (le_of_lt hq) hδ_le_c
        exact (le_div_iff₀ hpos).mp hlt
      nlinarith [norm_nonneg (h, k)]
    calc ‖(f (κ₀ + h, α₀ + k) - f (κ₀, α₀ + k) - deriv (fun w : ℂ => f (w, α₀ + k)) κ₀ * h) +
            ((deriv (fun w : ℂ => f (w, α₀ + k)) κ₀ - dκ) * h) +
            (f (κ₀, α₀ + k) - f (κ₀, α₀) - dα * k)‖
        ≤ ‖(f (κ₀ + h, α₀ + k) - f (κ₀, α₀ + k) - deriv (fun w : ℂ => f (w, α₀ + k)) κ₀ * h) +
            ((deriv (fun w : ℂ => f (w, α₀ + k)) κ₀ - dκ) * h)‖ +
          ‖f (κ₀, α₀ + k) - f (κ₀, α₀) - dα * k‖ := norm_add_le _ _
      _ ≤ ‖f (κ₀ + h, α₀ + k) - f (κ₀, α₀ + k) - deriv (fun w : ℂ => f (w, α₀ + k)) κ₀ * h‖ +
          ‖(deriv (fun w : ℂ => f (w, α₀ + k)) κ₀ - dκ) * h‖ +
          ‖f (κ₀, α₀ + k) - f (κ₀, α₀) - dα * k‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 2 * M * ‖h‖ ^ 2 + M * ‖k‖ * ‖h‖ + c / 2 * ‖k‖ := by linarith
      _ ≤ (3 * M + 1) * ‖(h, k)‖ ^ 2 + c / 2 * ‖(h, k)‖ := by
          have : c / 2 * ‖k‖ ≤ c / 2 * ‖(h, k)‖ := by gcongr
          linarith
      _ ≤ c / 2 * ‖(h, k)‖ + c / 2 * ‖(h, k)‖ := by linarith
      _ = c * ‖(h, k)‖ := by ring
  exact hFDeriv.differentiableAt

/-- **GAP-F11:** The Floquet discriminant `(κ₀, α) ↦ floquetTrace κ₀ α` is jointly
    holomorphic (entire) on `ℂ × ℂ`. -/
theorem floquetTrace_jointly_differentiable :
    Differentiable ℂ (fun p : ℂ × ℂ => floquetTrace p.1 p.2) := by
  refine osgood_differentiable_prod (fun p => floquetTrace p.1 p.2)
    (fun α => theorem4_diff_k0 α) (fun κ => theorem4_diff_alpha κ) ?_
  rintro ⟨κ₀, α₀⟩
  let Rκ : ℝ := ‖κ₀‖ + 2
  let Rα : ℝ := ‖α₀‖ + 2
  let M : ℝ := 2 * Real.exp (Real.pi * Rκ + 4 * Rα)
  refine ⟨M, by positivity, fun κ α hκ hα => ?_⟩
  have hκ_le : ‖κ‖ ≤ Rκ := by
    calc ‖κ‖ = ‖(κ - κ₀) + κ₀‖ := by ring_nf
      _ ≤ ‖κ - κ₀‖ + ‖κ₀‖ := norm_add_le _ _
      _ ≤ 2 + ‖κ₀‖ := by linarith
      _ = Rκ := by ring
  have hα_le : ‖α‖ ≤ Rα := by
    calc ‖α‖ = ‖(α - α₀) + α₀‖ := by ring_nf
      _ ≤ ‖α - α₀‖ + ‖α₀‖ := norm_add_le _ _
      _ ≤ 2 + ‖α₀‖ := by linarith
      _ = Rα := by ring
  have hbound := theorem4_exp_bound κ α
  have hpi : 0 ≤ Real.pi := le_of_lt Real.pi_pos
  have hexp_le : Real.pi * ‖κ‖ + 4 * ‖α‖ ≤ Real.pi * Rκ + 4 * Rα := by
    have h1 : Real.pi * ‖κ‖ ≤ Real.pi * Rκ := mul_le_mul_of_nonneg_left hκ_le hpi
    linarith
  calc ‖floquetTrace κ α‖
      ≤ 2 * Real.exp (Real.pi * ‖κ‖ + 4 * ‖α‖) := hbound
    _ ≤ 2 * Real.exp (Real.pi * Rκ + 4 * Rα) := by gcongr

-- ============================================================================
-- BLOCK 2: GAP-F10 — Formal Witnesses (N1 Semicircle, N3 Helix, C2 Saddle)
-- ============================================================================

/-- Uniqueness of normalized Frenet-Serret solutions on `ℝ`. -/
lemma frenet_solution_unique {L : ℝ} (D : CurvatureTorsionData L)
    {γ₁ γ₂ : ℝ → Fin 3 → ℝ} {F₁ F₂ : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (h1 : IsFrenetSolution D γ₁ F₁) (h2 : IsFrenetSolution D γ₂ F₂) :
    (∀ s, F₁ s = F₂ s) ∧ (∀ s, γ₁ s = γ₂ s) := by
  rcases h1 with ⟨hF10, hγ10, hSO3_1, hF1d, hγ1d⟩
  rcases h2 with ⟨hF20, hγ20, hSO3_2, hF2d, hγ2d⟩
  have hskew : ∀ κ τ : ℝ, (frenetMatrix κ τ).transpose = -frenetMatrix κ τ := by
    intro κ τ; ext i j; fin_cases i <;> fin_cases j <;> simp [frenetMatrix]
  have hGconst : ∀ s i j, (F₁ s * (F₂ s).transpose) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    have hGd : ∀ i j s, HasDerivAt (fun t => (F₁ t * (F₂ t).transpose) i j) 0 s := by
      intro i j s
      have hterm : ∀ k : Fin 3,
          HasDerivAt (fun t => F₁ t i k * F₂ t j k)
            ((F₁ s * frenetMatrix (D.κ s) (D.τ s)) i k * F₂ s j k +
              F₁ s i k * (F₂ s * frenetMatrix (D.κ s) (D.τ s)) j k) s := fun k =>
        (hasDerivAt_matrix_entry (hF1d s) i k).mul (hasDerivAt_matrix_entry (hF2d s) j k)
      have hsum : HasDerivAt (fun t => ∑ k : Fin 3, F₁ t i k * F₂ t j k)
          (∑ k : Fin 3,
            ((F₁ s * frenetMatrix (D.κ s) (D.τ s)) i k * F₂ s j k +
              F₁ s i k * (F₂ s * frenetMatrix (D.κ s) (D.τ s)) j k)) s := by
        simpa using HasDerivAt.sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin 3))) => hterm k)
      have hzero :
          (∑ k : Fin 3,
            ((F₁ s * frenetMatrix (D.κ s) (D.τ s)) i k * F₂ s j k +
              F₁ s i k * (F₂ s * frenetMatrix (D.κ s) (D.τ s)) j k)) = 0 := by
        have hrew :
            (∑ k : Fin 3,
              ((F₁ s * frenetMatrix (D.κ s) (D.τ s)) i k * F₂ s j k +
                F₁ s i k * (F₂ s * frenetMatrix (D.κ s) (D.τ s)) j k)) =
            ((F₁ s * frenetMatrix (D.κ s) (D.τ s)) * (F₂ s).transpose +
              F₁ s * (F₂ s * frenetMatrix (D.κ s) (D.τ s)).transpose) i j := by
          simp [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_add_distrib]
          congr! 3; ring
        rw [hrew, Matrix.transpose_mul, hskew]
        have hmat :
            F₁ s * frenetMatrix (D.κ s) (D.τ s) * (F₂ s).transpose +
              F₁ s * (-frenetMatrix (D.κ s) (D.τ s) * (F₂ s).transpose) = 0 := by
          simp [Matrix.mul_assoc]
        rw [hmat]; rfl
      rw [hzero] at hsum
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using hsum
    intro s i j
    have hc := is_const_of_deriv_eq_zero
      (fun t => (hGd i j t).differentiableAt) (fun t => (hGd i j t).deriv) s 0
    have h0 : (F₁ 0 * (F₂ 0).transpose) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      simp [hF10, hF20]
    exact hc.trans h0
  have hFeq : ∀ s, F₁ s = F₂ s := by
    intro s
    have hG : F₁ s * (F₂ s).transpose = 1 := by ext i j; exact hGconst s i j
    rw [← Matrix.mul_one (F₁ s), ← (hSO3_2 s).1, ← Matrix.mul_assoc, hG, Matrix.one_mul]
  have hγeq : ∀ s, γ₁ s = γ₂ s := by
    intro s
    ext i
    have hd : ∀ t, HasDerivAt (fun u => γ₁ u i - γ₂ u i) 0 t := fun t => by
      simpa [hFeq t] using (hγ1d t i).sub (hγ2d t i)
    have hc := is_const_of_deriv_eq_zero
      (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s 0
    have h0 : γ₁ 0 i - γ₂ 0 i = 0 := by simp [hγ10, hγ20]
    linarith
  exact ⟨hFeq, hγeq⟩

-- --- N1: Semicircle (`L = π`, `κ ≡ 1`, `τ ≡ 0`) ---

/-- Negative control N1: semicircle Frenet data `(κ ≡ 1, τ ≡ 0)` of length `L = π`. -/
noncomputable def semicircleData : CurvatureTorsionData Real.pi where
  hL := Real.pi_pos
  κ := fun _ => 1
  τ := fun _ => 0
  hκ_smooth := contDiff_const
  hτ_smooth := contDiff_const
  hκ_pos := fun _ => zero_lt_one
  hκ_periodic := fun _ => rfl
  hτ_periodic := fun _ => rfl

/-- The semicircle `(circleCurve 1, circleFrame 1)` is a normalized Frenet solution
    for `semicircleData`. -/
lemma semicircle_isFrenetSolution :
    IsFrenetSolution semicircleData (circleCurve 1) (circleFrame 1) := by
  have h := unitCircle_witness.1
  rcases h with ⟨hF0, hγ0, hSO3, hFd, hγd⟩
  refine ⟨hF0, hγ0, hSO3, ?_, hγd⟩
  intro s
  have hκ : unitCircleData.κ s = semicircleData.κ s := rfl
  have hτ : unitCircleData.τ s = semicircleData.τ s := by
    simp [unitCircleData, twoParamFamily, semicircleData]
  simpa [hκ, hτ] using hFd s

/-- **GAP-F10 (N1 Semicircle):** The semicircle of length `π` (`κ ≡ 1, τ ≡ 0`) fails
    tangent closure, fails position closure, and is not a closed curve in `ℝ³`. -/
theorem witness_N1_semicircle_not_closed :
    ¬ TangentClosed (circleFrame 1) Real.pi ∧
    ¬ PositionClosed (circleCurve 1) Real.pi ∧
    ¬ IsClosedCurveInR3 Real.pi semicircleData := by
  have hnotT : ¬ TangentClosed (circleFrame 1) Real.pi := by
    intro hT
    have h0 := hT 0
    simp [circleFrame] at h0
    linarith
  have hnotP : ¬ PositionClosed (circleCurve 1) Real.pi := by
    intro hP
    have h1 := congrFun hP 1
    simp [circleCurve] at h1
  have hnotC : ¬ IsClosedCurveInR3 Real.pi semicircleData := by
    rintro ⟨γ, F, hsol, _, hpc⟩
    have ⟨_, hγeq⟩ := frenet_solution_unique semicircleData hsol semicircle_isFrenetSolution
    apply hnotP
    unfold PositionClosed
    rw [← hγeq Real.pi, ← hγeq 0]
    exact hpc
  exact ⟨hnotT, hnotP, hnotC⟩

-- --- N3: Circular Helix (`κ ≡ 1`, `τ ≡ 1`, `L = √2 π`) ---

/-- Negative control N3: circular helix Frenet data `(κ ≡ 1, τ ≡ 1)` of length `L = √2 π`. -/
noncomputable def helixData : CurvatureTorsionData (Real.sqrt 2 * Real.pi) where
  hL := mul_pos (Real.sqrt_pos.mpr zero_lt_two) Real.pi_pos
  κ := fun _ => 1
  τ := fun _ => 1
  hκ_smooth := contDiff_const
  hτ_smooth := contDiff_const
  hκ_pos := fun _ => zero_lt_one
  hκ_periodic := fun _ => rfl
  hτ_periodic := fun _ => rfl

/-- Explicit normalized circular helix with `κ ≡ 1, τ ≡ 1` and `γ(0) = 0, F(0) = I₃`. -/
noncomputable def helixCurve (s : ℝ) : Fin 3 → ℝ :=
  ![s / 2 + Real.sin (Real.sqrt 2 * s) / (2 * Real.sqrt 2),
    (1 - Real.cos (Real.sqrt 2 * s)) / 2,
    s / 2 - Real.sin (Real.sqrt 2 * s) / (2 * Real.sqrt 2)]

/-- Explicit Frenet frame `F(s) = exp(s Ω_FS(1, 1)) ∈ SO(3)` along the circular helix. -/
noncomputable def helixFrame (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(1 + Real.cos (Real.sqrt 2 * s)) / 2, -Real.sin (Real.sqrt 2 * s) / Real.sqrt 2,
       (1 - Real.cos (Real.sqrt 2 * s)) / 2;
     Real.sin (Real.sqrt 2 * s) / Real.sqrt 2, Real.cos (Real.sqrt 2 * s),
       -Real.sin (Real.sqrt 2 * s) / Real.sqrt 2;
     (1 - Real.cos (Real.sqrt 2 * s)) / 2, Real.sin (Real.sqrt 2 * s) / Real.sqrt 2,
       (1 + Real.cos (Real.sqrt 2 * s)) / 2]

/-- `(helixCurve, helixFrame)` is the normalized Frenet-Serret solution for `helixData`. -/
lemma helix_isFrenetSolution :
    IsFrenetSolution helixData helixCurve helixFrame := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_mul : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [helixFrame]
  · ext i; fin_cases i <;> simp [helixCurve]
  · intro s
    set c := Real.cos (Real.sqrt 2 * s)
    set sn := Real.sin (Real.sqrt 2 * s)
    have hcs : c ^ 2 + sn ^ 2 = 1 := Real.cos_sq_add_sin_sq (Real.sqrt 2 * s)
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, helixFrame,
          Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.head_fin_const,
          Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
        field_simp [hsq2_ne] <;>
        nlinarith [hcs, hsq2, hsq2_mul]
    · rw [Matrix.det_fin_three]
      simp only [helixFrame, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.head_fin_const,
        Fin.isValue]
      have h1 : sn / Real.sqrt 2 * (sn / Real.sqrt 2) = sn ^ 2 / 2 := by
        rw [div_mul_div_comm, hsq2_mul, sq]
      change (1 + c) / 2 * c * ((1 + c) / 2) -
          (1 + c) / 2 * (-sn / Real.sqrt 2) * (sn / Real.sqrt 2) -
          -sn / Real.sqrt 2 * (sn / Real.sqrt 2) * ((1 + c) / 2) +
          -sn / Real.sqrt 2 * (-sn / Real.sqrt 2) * ((1 - c) / 2) +
          (1 - c) / 2 * (sn / Real.sqrt 2) * (sn / Real.sqrt 2) -
          (1 - c) / 2 * c * ((1 - c) / 2) = 1
      calc (1 + c) / 2 * c * ((1 + c) / 2) -
            (1 + c) / 2 * (-sn / Real.sqrt 2) * (sn / Real.sqrt 2) -
            -sn / Real.sqrt 2 * (sn / Real.sqrt 2) * ((1 + c) / 2) +
            -sn / Real.sqrt 2 * (-sn / Real.sqrt 2) * ((1 - c) / 2) +
            (1 - c) / 2 * (sn / Real.sqrt 2) * (sn / Real.sqrt 2) -
            (1 - c) / 2 * c * ((1 - c) / 2)
          = c ^ 2 + 2 * (sn / Real.sqrt 2 * (sn / Real.sqrt 2)) := by ring
        _ = c ^ 2 + 2 * (sn ^ 2 / 2) := by rw [h1]
        _ = c ^ 2 + sn ^ 2 := by ring
        _ = 1 := hcs
  · intro s
    have hlin : HasDerivAt (fun t : ℝ => Real.sqrt 2 * t) (Real.sqrt 2) s := by
      simpa using (hasDerivAt_id s).const_mul (Real.sqrt 2)
    have hcos : HasDerivAt (fun t : ℝ => Real.cos (Real.sqrt 2 * t))
        (-Real.sin (Real.sqrt 2 * s) * Real.sqrt 2) s :=
      (Real.hasDerivAt_cos (Real.sqrt 2 * s)).comp s hlin
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (Real.sqrt 2 * t))
        (Real.cos (Real.sqrt 2 * s) * Real.sqrt 2) s :=
      (Real.hasDerivAt_sin (Real.sqrt 2 * s)).comp s hlin
    refine hasDerivAt_matrix_of_entries (fun i j => ?_)
    fin_cases i <;> fin_cases j <;>
      simp only [helixFrame, helixData, frenetMatrix, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.head_fin_const, Fin.isValue]
    · convert ((hasDerivAt_const s (1 : ℝ)).add hcos).div_const 2 using 1
      field_simp [hsq2_ne]; linear_combination -Real.sin (Real.sqrt 2 * s) * hsq2_mul
    · convert hsin.neg.div_const (Real.sqrt 2) using 1
      field_simp [hsq2_ne]; ring
    · convert ((hasDerivAt_const s (1 : ℝ)).sub hcos).div_const 2 using 1
      field_simp [hsq2_ne]; linear_combination -Real.sin (Real.sqrt 2 * s) * hsq2
    · convert hsin.div_const (Real.sqrt 2) using 1
      field_simp [hsq2_ne]
    · convert hcos using 1
      field_simp [hsq2_ne]
    · convert hsin.neg.div_const (Real.sqrt 2) using 1
      field_simp [hsq2_ne]
    · convert ((hasDerivAt_const s (1 : ℝ)).sub hcos).div_const 2 using 1
      field_simp [hsq2_ne]; linear_combination -Real.sin (Real.sqrt 2 * s) * hsq2
    · convert hsin.div_const (Real.sqrt 2) using 1
      field_simp [hsq2_ne]; ring
    · convert ((hasDerivAt_const s (1 : ℝ)).add hcos).div_const 2 using 1
      field_simp [hsq2_ne]; linear_combination -Real.sin (Real.sqrt 2 * s) * hsq2_mul
  · intro s i
    have hlin : HasDerivAt (fun t : ℝ => Real.sqrt 2 * t) (Real.sqrt 2) s := by
      simpa using (hasDerivAt_id s).const_mul (Real.sqrt 2)
    have hcos : HasDerivAt (fun t : ℝ => Real.cos (Real.sqrt 2 * t))
        (-Real.sin (Real.sqrt 2 * s) * Real.sqrt 2) s :=
      (Real.hasDerivAt_cos (Real.sqrt 2 * s)).comp s hlin
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (Real.sqrt 2 * t))
        (Real.cos (Real.sqrt 2 * s) * Real.sqrt 2) s :=
      (Real.hasDerivAt_sin (Real.sqrt 2 * s)).comp s hlin
    fin_cases i
    · simp only [helixCurve, helixFrame, Matrix.cons_val_zero, Matrix.of_apply, Fin.isValue]
      convert ((hasDerivAt_id s).div_const 2).add (hsin.div_const (2 * Real.sqrt 2)) using 1
      field_simp [hsq2_ne]; ring
    · simp only [helixCurve, helixFrame, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.of_apply, Matrix.cons_val_zero, Fin.isValue]
      convert ((hasDerivAt_const s (1 : ℝ)).sub hcos).div_const 2 using 1
      field_simp [hsq2_ne]; linear_combination -Real.sin (Real.sqrt 2 * s) * hsq2
    · simp only [helixCurve, helixFrame, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.head_fin_const, Fin.isValue]
      convert ((hasDerivAt_id s).div_const 2).sub (hsin.div_const (2 * Real.sqrt 2)) using 1
      field_simp [hsq2_ne]; ring

/-- **GAP-F10 (N3 Circular Helix — Strict Level 2 vs Level 3 Separation):**
    For `κ ≡ 1, τ ≡ 1, L = √2 π`, the Frenet frame closes (`FrameClosed`),
    yet the curve position fails to close (`¬ PositionClosed`), and hence
    `¬ IsClosedCurveInR3 (√2 π) helixData`. -/
theorem witness_N3_helix_level2_not_level3 :
    IsFrenetSolution helixData helixCurve helixFrame ∧
    FrameClosed helixFrame (Real.sqrt 2 * Real.pi) ∧
    ¬ PositionClosed helixCurve (Real.sqrt 2 * Real.pi) ∧
    ¬ IsClosedCurveInR3 (Real.sqrt 2 * Real.pi) helixData := by
  have harg : Real.sqrt 2 * (Real.sqrt 2 * Real.pi) = 2 * Real.pi := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc Real.sqrt 2 * (Real.sqrt 2 * Real.pi)
        = (Real.sqrt 2 * Real.sqrt 2) * Real.pi := by ring
      _ = 2 * Real.pi := by rw [hsq]
  have hfc : FrameClosed helixFrame (Real.sqrt 2 * Real.pi) := by
    unfold FrameClosed
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [helixFrame, harg, Real.cos_two_pi, Real.sin_two_pi]
  have hnotP : ¬ PositionClosed helixCurve (Real.sqrt 2 * Real.pi) := by
    intro hP
    have h0 := congrFun hP 0
    simp [helixCurve, harg, Real.sin_two_pi] at h0
    exact Real.pi_ne_zero h0
  have hnotC : ¬ IsClosedCurveInR3 (Real.sqrt 2 * Real.pi) helixData := by
    rintro ⟨γ, F, hsol, _, hpc⟩
    have ⟨_, hγeq⟩ := frenet_solution_unique helixData hsol helix_isFrenetSolution
    apply hnotP
    unfold PositionClosed
    rw [← hγeq (Real.sqrt 2 * Real.pi), ← hγeq 0]
    exact hpc
  exact ⟨helix_isFrenetSolution, hfc, hnotP, hnotC⟩

-- --- C2: Trigonometric Saddle Curve (`γ(t) = (cos t, sin t, 1/2 cos 2t)`) ---

/-- Witness C2: closed non-planar trigonometric saddle curve
    `γ(t) = (cos t, sin t, 1/2 cos(2t))` in `ℝ³`. -/
noncomputable def saddleCurve (t : ℝ) : Fin 3 → ℝ :=
  ![Real.cos t, Real.sin t, (1 / 2 : ℝ) * Real.cos (2 * t)]

/-- **GAP-F10 (C2 Trigonometric Saddle):** `saddleCurve` is `C^∞`, `2π`-periodic,
    everywhere regular (`‖deriv saddleCurve t‖ ≠ 0`), and strictly non-planar. -/
theorem witness_C2_saddle_closed_nonplanar :
    ContDiff ℝ (⊤ : ℕ∞) saddleCurve ∧
    (∀ t : ℝ, saddleCurve (t + 2 * Real.pi) = saddleCurve t) ∧
    (∀ t : ℝ, ‖deriv saddleCurve t‖ ≠ 0) ∧
    ¬ ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ ∀ t : ℝ, dotProduct n (saddleCurve t - saddleCurve 0) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [contDiff_pi]
    intro i
    fin_cases i
    · simpa [saddleCurve] using Real.contDiff_cos
    · simpa [saddleCurve] using Real.contDiff_sin
    · simp only [saddleCurve, Matrix.cons_val_two, Matrix.head_cons, Matrix.head_fin_const,
        Fin.isValue]
      exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  · intro t
    ext i
    have hcos2 : Real.cos (2 * (t + 2 * Real.pi)) = Real.cos (2 * t) := by
      have h2 : 2 * (t + 2 * Real.pi) = 2 * t + (2 : ℤ) * (2 * Real.pi) := by push_cast; ring
      rw [h2, Real.cos_add_int_mul_two_pi]
    fin_cases i <;>
      simp [saddleCurve, Real.cos_add_two_pi, Real.sin_add_two_pi, hcos2]
  · intro t
    have hd : HasDerivAt saddleCurve
        ![-Real.sin t, Real.cos t, -Real.sin (2 * t)] t := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa [saddleCurve] using Real.hasDerivAt_cos t
      · simpa [saddleCurve] using Real.hasDerivAt_sin t
      · have hlin : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
          simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
        have hd3 := ((Real.hasDerivAt_cos (2 * t)).comp t hlin).const_mul (1 / 2 : ℝ)
        have hval : (1 / 2 : ℝ) * (-Real.sin (2 * t) * 2) = -Real.sin (2 * t) := by ring
        rw [hval] at hd3
        simpa [saddleCurve] using hd3
    rw [hd.deriv]
    intro h0
    have hvec : (![-Real.sin t, Real.cos t, -Real.sin (2 * t)] : Fin 3 → ℝ) = 0 :=
      norm_eq_zero.mp h0
    have hsin0 : Real.sin t = 0 := by
      have := congrFun hvec 0; simp at this; linarith
    have hcos0 : Real.cos t = 0 := by
      have := congrFun hvec 1; simpa using this
    nlinarith [Real.cos_sq_add_sin_sq t]
  · rintro ⟨n, hn_ne, hplane⟩
    have hpi := hplane Real.pi
    have hhalf := hplane (Real.pi / 2)
    have hqtr := hplane (Real.pi / 4)
    have h2half : 2 * (Real.pi / 2) = Real.pi := by ring
    have h2qtr : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    simp [dotProduct, Fin.sum_univ_three, saddleCurve, h2half, h2qtr,
      Real.cos_pi, Real.sin_pi, Real.cos_two_pi, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_pi_div_four, Real.sin_pi_div_four] at hpi hhalf hqtr
    have hn0 : n 0 = 0 := hpi.resolve_right (by norm_num)
    have hn2 : n 2 = n 1 := by linarith
    have hn1_eq : (Real.sqrt 2 / 2 - 1 / 2) * n 1 = 0 := by
      rw [hn0, hn2] at hqtr
      linarith
    have hsq2_ne1 : Real.sqrt 2 / 2 - 1 / 2 ≠ 0 := by
      intro heq
      have hsq : Real.sqrt 2 = 1 := by linarith
      have h2 : (2 : ℝ) = 1 := by
        have := congrArg (fun x : ℝ => x ^ 2) hsq
        norm_num [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)] at this
      norm_num at h2
    have hn1 : n 1 = 0 := (mul_eq_zero.mp hn1_eq).resolve_left hsq2_ne1
    have hn2' : n 2 = 0 := by linarith
    apply hn_ne
    ext i
    fin_cases i <;> simp [hn0, hn1, hn2']

-- ============================================================================
-- BLOCK 3: Theorem 6b — Exact SE(3) Symmetry Reduction on `Δ = 2`
-- ============================================================================

private lemma spinor_ode_unique_local {ψ : ℝ → ℂ} {a₁ b₁ a₂ b₂ : ℝ → ℂ} {s₀ : ℝ}
    (ha₁ : ∀ s, HasDerivAt a₁ (-(1 / 2 : ℂ) * ψ s * starRingEnd ℂ (b₁ s)) s)
    (hb₁ : ∀ s, HasDerivAt b₁ ((1 / 2 : ℂ) * ψ s * starRingEnd ℂ (a₁ s)) s)
    (ha₂ : ∀ s, HasDerivAt a₂ (-(1 / 2 : ℂ) * ψ s * starRingEnd ℂ (b₂ s)) s)
    (hb₂ : ∀ s, HasDerivAt b₂ ((1 / 2 : ℂ) * ψ s * starRingEnd ℂ (a₂ s)) s)
    (h0a : a₁ s₀ = a₂ s₀) (h0b : b₁ s₀ = b₂ s₀) :
    ∀ s, a₁ s = a₂ s ∧ b₁ s = b₂ s := by
  set da : ℝ → ℂ := fun s => a₁ s - a₂ s
  set db : ℝ → ℂ := fun s => b₁ s - b₂ s
  set E : ℝ → ℝ := fun s => ‖da s‖ ^ 2 + ‖db s‖ ^ 2
  have hE_deriv : ∀ s, HasDerivAt E 0 s := by
    intro s
    have hda : HasDerivAt da (-(1 / 2 : ℂ) * ψ s * starRingEnd ℂ (db s)) s := by
      convert (ha₁ s).sub (ha₂ s) using 1; simp only [db, map_sub]; ring
    have hdb : HasDerivAt db ((1 / 2 : ℂ) * ψ s * starRingEnd ℂ (da s)) s := by
      convert (hb₁ s).sub (hb₂ s) using 1; simp only [da, map_sub]; ring
    convert hda.norm_sq.add hdb.norm_sq using 1
    simp [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hE_const : ∀ s, E s = E s₀ :=
    fun s => is_const_of_deriv_eq_zero (fun t => (hE_deriv t).differentiableAt)
      (fun t => (hE_deriv t).deriv) s s₀
  have hE0 : E s₀ = 0 := by simp [E, da, db, h0a, h0b]
  intro s
  have hEs : ‖da s‖ ^ 2 + ‖db s‖ ^ 2 = 0 := by simpa [E, hE0] using hE_const s
  have hda0 : da s = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖da s‖, sq_nonneg ‖db s‖])
  have hdb0 : db s = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖da s‖, sq_nonneg ‖db s‖])
  exact ⟨sub_eq_zero.mp hda0, sub_eq_zero.mp hdb0⟩

private lemma twoParam_isSpinorSolution (κ₀ α : ℝ) (hκ : 0 < κ₀) :
    IsSpinorSolution (twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ))
      (twoParamA κ₀ α) (twoParamB κ₀ α) := by
  have hcurv : complexBishopCurvature (twoParamFamily κ₀ α hκ) =
      twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ) := by
    ext s
    have hph : bishopPhase (twoParamFamily κ₀ α hκ).τ s = 2 * α * Real.sin s := by
      have hd : ∀ t, HasDerivAt (fun u : ℝ => 2 * α * Real.sin u)
          ((twoParamFamily κ₀ α hκ).τ t) t := fun t => by
        simpa [twoParamFamily, mul_assoc] using (Real.hasDerivAt_sin t).const_mul (2 * α)
      have hint : IntervalIntegrable (twoParamFamily κ₀ α hκ).τ volume 0 s :=
        (twoParamFamily κ₀ α hκ).hτ_smooth.continuous.intervalIntegrable 0 s
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hint
      simpa [bishopPhase] using hftc
    rw [complexBishopCurvature, hph]
    simp only [twoParamBishopCurvature, twoParamFamily]
    push_cast
    congr 2
    ring
  have h := theorem3_chen_classical_frenet (2 * Real.pi) (twoParamFamily κ₀ α hκ)
  rwa [hcurv] at h

private lemma twoParamA_pi_im_zero (κ₀ α : ℝ) (hκ : 0 < κ₀) :
    (twoParamA κ₀ α Real.pi).im = 0 := by
  set ψ := twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)
  set a := twoParamA κ₀ α
  set b := twoParamB κ₀ α
  have hS : IsSpinorSolution ψ a b := twoParam_isSpinorSolution κ₀ α hκ
  have hψ_sym : ∀ s, ψ (Real.pi - s) = ψ s := by
    intro s; simp [ψ, twoParamBishopCurvature, Real.sin_pi_sub]
  set a₁ : ℝ → ℂ := fun s => starRingEnd ℂ (b Real.pi) * b (Real.pi - s) +
    starRingEnd ℂ (a Real.pi) * a (Real.pi - s)
  set b₁ : ℝ → ℂ := fun s => -a Real.pi * b (Real.pi - s) + b Real.pi * a (Real.pi - s)
  have hsub : ∀ s, HasDerivAt (fun t : ℝ => Real.pi - t) (-1 : ℝ) s := fun s => by
    simpa using (hasDerivAt_const s Real.pi).sub (hasDerivAt_id s)
  have ha₁ : ∀ s, HasDerivAt a₁ (-(1 / 2 : ℂ) * ψ s * starRingEnd ℂ (b₁ s)) s := by
    intro s
    have hbr := (hS.2.2.2.2 (Real.pi - s)).scomp s (hsub s)
    have har := (hS.2.2.2.1 (Real.pi - s)).scomp s (hsub s)
    convert (hbr.const_mul (starRingEnd ℂ (b Real.pi))).add
      (har.const_mul (starRingEnd ℂ (a Real.pi))) using 1
    simp only [b₁, hψ_sym s, map_add, map_mul, map_neg, Complex.conj_conj,
      Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one]
    ring
  have hb₁ : ∀ s, HasDerivAt b₁ ((1 / 2 : ℂ) * ψ s * starRingEnd ℂ (a₁ s)) s := by
    intro s
    have hbr := (hS.2.2.2.2 (Real.pi - s)).scomp s (hsub s)
    have har := (hS.2.2.2.1 (Real.pi - s)).scomp s (hsub s)
    convert (hbr.const_mul (-a Real.pi)).add (har.const_mul (b Real.pi)) using 1
    simp only [a₁, hψ_sym s, map_add, map_mul, Complex.conj_conj,
      Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one]
    ring
  have hnorm : starRingEnd ℂ (b Real.pi) * b Real.pi + starRingEnd ℂ (a Real.pi) * a Real.pi = 1 := by
    have hn := normSq_add_eq_one_of_isSU2 (hS.2.2.1 Real.pi)
    rw [mul_comm _ (b Real.pi), mul_comm _ (a Real.pi), Complex.mul_conj, Complex.mul_conj,
      ← Complex.ofReal_add]
    exact_mod_cast (show Complex.normSq (b Real.pi) + Complex.normSq (a Real.pi) = 1 by
      simp only [Complex.normSq_apply]; nlinarith)
  have h0a : a 0 = a₁ 0 := by simp [a₁, hS.1, hnorm]
  have h0b : b 0 = b₁ 0 := by simp [b₁, hS.2.1]; ring
  have heq := (spinor_ode_unique_local hS.2.2.2.1 hS.2.2.2.2 ha₁ hb₁ h0a h0b Real.pi).1
  have hpi : a Real.pi = starRingEnd ℂ (a Real.pi) := by
    simpa [a₁, sub_self, hS.1, hS.2.1] using heq
  have him := congrArg Complex.im hpi
  simp at him
  linarith

/-- Time-reversal symmetry of `(twoParamA, twoParamB)` on the `Δ(κ₀, α) = 2` branch:
    when `(twoParamB κ₀ α π).re = 0`, we have for all `s ∈ ℝ`:
    `a(2π - s) = conj(a(s))` and `b(2π - s) = -conj(b(s))`. -/
theorem twoParam_spinor_reflection_on_Delta_two (κ₀ α : ℝ) (hκ : 0 < κ₀)
    (hB : (twoParamB κ₀ α Real.pi).re = 0) :
    ∀ s : ℝ, twoParamA κ₀ α (2 * Real.pi - s) = starRingEnd ℂ (twoParamA κ₀ α s) ∧
      twoParamB κ₀ α (2 * Real.pi - s) = -starRingEnd ℂ (twoParamB κ₀ α s) := by
  set ψ := twoParamBishopCurvature (κ₀ : ℂ) (α : ℂ)
  set a := twoParamA κ₀ α
  set b := twoParamB κ₀ α
  have hS : IsSpinorSolution ψ a b := twoParam_isSpinorSolution κ₀ α hκ
  have hψ_sym : ∀ s, starRingEnd ℂ (ψ (2 * Real.pi - s)) = ψ s := by
    intro s
    simp only [ψ, twoParamBishopCurvature, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      map_ofNat, Complex.conj_I, Real.sin_two_pi_sub]
    congr 2
    push_cast
    ring
  set f : ℝ → ℂ := fun s => starRingEnd ℂ (a (2 * Real.pi - s))
  set g : ℝ → ℂ := fun s => -starRingEnd ℂ (b (2 * Real.pi - s))
  have hsub : ∀ s, HasDerivAt (fun t : ℝ => 2 * Real.pi - t) (-1 : ℝ) s := fun s => by
    simpa using (hasDerivAt_const s (2 * Real.pi)).sub (hasDerivAt_id s)
  have hf : ∀ s, HasDerivAt f (-(1 / 2 : ℂ) * ψ s * starRingEnd ℂ (g s)) s := by
    intro s
    have har := (hS.2.2.2.1 (2 * Real.pi - s)).scomp s (hsub s)
    have hcar := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s har
    convert hcar using 1
    simp only [g, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_neg, map_mul,
      Complex.conj_conj, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one,
      map_div₀, map_one, map_ofNat, hψ_sym s]
    ring
  have hg : ∀ s, HasDerivAt g ((1 / 2 : ℂ) * ψ s * starRingEnd ℂ (f s)) s := by
    intro s
    have hbr := (hS.2.2.2.2 (2 * Real.pi - s)).scomp s (hsub s)
    have hcbr := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hbr).neg
    convert hcbr using 1
    simp only [f, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_neg, map_mul,
      Complex.conj_conj, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one,
      map_div₀, map_one, map_ofNat, hψ_sym s]
    ring
  have haim : (a Real.pi).im = 0 := twoParamA_pi_im_zero κ₀ α hκ
  have h2pi_sub : 2 * Real.pi - Real.pi = Real.pi := by ring
  have hpa : a Real.pi = f Real.pi := by
    simp only [f, h2pi_sub]
    apply Complex.ext
    · simp
    · simp [haim]
  have hpb : b Real.pi = g Real.pi := by
    simp only [g, h2pi_sub]
    apply Complex.ext
    · simp [hB]
    · simp
  have hall := spinor_ode_unique_local hS.2.2.2.1 hS.2.2.2.2 hf hg hpa hpb
  intro s
  have ⟨ha_s, hb_s⟩ := hall s
  constructor
  · have h := congrArg (starRingEnd ℂ) ha_s
    simpa [f] using h.symm
  · have h := congrArg (fun z => -starRingEnd ℂ z) hb_s
    simpa [g] using h.symm

/-- **Theorem 6b (Exact SE(3) Symmetry Reduction on `Δ(κ₀, α) = 2`):**
    On the `Δ(κ₀, α) = 2` branch (`(twoParamB κ₀ α π).re = 0`), the `y`-component
    of the position displacement vanishes identically: `(twoParamDisp κ₀ α) 1 = 0`. -/
theorem twoParamDisp_y_eq_zero_on_Delta_two (κ₀ α : ℝ) (hκ : 0 < κ₀)
    (hB : (twoParamB κ₀ α Real.pi).re = 0) :
    twoParamDisp κ₀ α 1 = 0 := by
  have hrefl := twoParam_spinor_reflection_on_Delta_two κ₀ α hκ hB
  let h : ℝ → ℝ := fun s => spinorTangent (twoParamA κ₀ α s) (twoParamB κ₀ α s) 1
  have hodd : ∀ s : ℝ, h (2 * Real.pi - s) = -h s := by
    intro s
    have ⟨ha, hb⟩ := hrefl s
    simp only [h, spinorTangent, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons,
      ha, hb, Complex.conj_conj, mul_neg, Complex.neg_re, Complex.neg_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  have hsub := intervalIntegral.integral_comp_sub_left h (2 * Real.pi) (a := (0 : ℝ)) (b := 2 * Real.pi)
  have hzero_eq : 2 * Real.pi - 2 * Real.pi = 0 := by ring
  have h2pi_eq : 2 * Real.pi - 0 = 2 * Real.pi := by ring
  rw [hzero_eq, h2pi_eq] at hsub
  have hneg : ∫ s in (0 : ℝ)..(2 * Real.pi), h (2 * Real.pi - s) =
      -(∫ s in (0 : ℝ)..(2 * Real.pi), h s) := by
    calc ∫ s in (0 : ℝ)..(2 * Real.pi), h (2 * Real.pi - s)
        = ∫ s in (0 : ℝ)..(2 * Real.pi), -h s := by
            congr 1; ext s; exact hodd s
      _ = -(∫ s in (0 : ℝ)..(2 * Real.pi), h s) := intervalIntegral.integral_neg
  have hmain : ∫ s in (0 : ℝ)..(2 * Real.pi), h s = -(∫ s in (0 : ℝ)..(2 * Real.pi), h s) := by
    linarith
  change ∫ s in (0 : ℝ)..(2 * Real.pi), h s = 0
  linarith

/-- **GAP-F13 Corollary (Direct Formulation on `floquetTrace = 2`):**
    Combines `DG26.ProofT4Locus.floquetTrace_eq_two_sub_four_sq` with
    `twoParamDisp_y_eq_zero_on_Delta_two`: whenever `floquetTrace κ₀ α = 2` with `κ₀ > 0`,
    `(twoParamB κ₀ α π).re = 0` and hence `twoParamDisp κ₀ α 1 = 0`. -/
theorem twoParamDisp_y_eq_zero_of_floquetTrace_eq_two (κ₀ α : ℝ) (hκ : 0 < κ₀)
    (hΔ : floquetTrace (κ₀ : ℂ) (α : ℂ) = 2) :
    twoParamDisp κ₀ α 1 = 0 := by
  have hsq : floquetTrace (κ₀ : ℂ) (α : ℂ) =
      ((2 - 4 * ((twoParamB κ₀ α Real.pi).re) ^ 2 : ℝ) : ℂ) :=
    DG26.ProofT4Locus.floquetTrace_eq_two_sub_four_sq κ₀ α hκ
  rw [hΔ] at hsq
  have hre : (2 : ℝ) = 2 - 4 * ((twoParamB κ₀ α Real.pi).re) ^ 2 := by
    exact_mod_cast hsq
  have hB : (twoParamB κ₀ α Real.pi).re = 0 := by
    have h0 : ((twoParamB κ₀ α Real.pi).re) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp h0
  exact twoParamDisp_y_eq_zero_on_Delta_two κ₀ α hκ hB

-- ============================================================================
-- BLOCK 4: GAP-F05 — Bishop Frame Existence & Parallel Transport Orthonormality
-- ============================================================================

/-- **GAP-F05 (Part 1 — Frenet to Bishop):** Every smooth curve equipped with a
    normalized Frenet-Serret frame `(γ, F_FS)` admits a normalized Bishop parallel
    frame `F_B : ℝ → SO(3)` satisfying `IsBishopSolution (frenetToBishopData D) γ F_B`. -/
theorem bishop_frame_exists_of_frenet {L : ℝ} (D : CurvatureTorsionData L)
    {γ : ℝ → Fin 3 → ℝ} {F_FS : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hFS : IsFrenetSolution D γ F_FS) :
    ∃ F_B : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      IsBishopSolution (frenetToBishopData D) γ F_B :=
  ⟨fun s => F_FS s * bishopHolonomyMatrix (-bishopPhase D.τ s),
    gauge_frenet_to_bishop D hFS⟩

/-- **GAP-F05 (Part 2 — Global Existence for Smooth Bishop Data):** For any smooth
    `BishopCurvatureData L` (allowing inflection points `κ = 0`), there exists a
    global normalized classical Bishop solution `(γ, F_B)` on all of `ℝ`. -/
theorem bishop_solution_exists_of_smooth {L : ℝ} (B : BishopCurvatureData L)
    (hk₁ : ContDiff ℝ (⊤ : ℕ∞) B.k₁) (hk₂ : ContDiff ℝ (⊤ : ℕ∞) B.k₂) :
    ∃ γ F_B, IsBishopSolution B γ F_B := by
  have hS := theorem3_chen_classical_bishop L B hk₁ hk₂
  set a : ℝ → ℂ := fun s => ∑' m, chenI B.ψ m s
  set b : ℝ → ℂ := fun s => ∑' m, chenJ B.ψ m s
  set F_B : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s => spinorToSO3 (a s) (b s)
  set γ : ℝ → Fin 3 → ℝ := fun s i => ∫ t in (0 : ℝ)..s, F_B t i 0
  have hFd : ∀ s, HasDerivAt F_B (F_B s * bishopMatrix (B.k₁ s) (B.k₂ s)) s := fun s =>
    hasDerivAt_spinorToSO3 (hS.2.2.2.1 s) (hS.2.2.2.2 s)
  have hF_cont : ∀ i : Fin 3, Continuous (fun t => F_B t i 0) := fun i =>
    continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_matrix_entry (hFd s) i 0).continuousAt
  refine ⟨γ, F_B, ?_, ?_, ?_, hFd, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [F_B, spinorToSO3, hS.1, hS.2.1]
  · ext i; simp [γ]
  · intro s
    exact isSO3_spinorToSO3 (hS.2.2.1 s)
  · intro s i
    exact intervalIntegral.integral_hasDerivAt_right
      ((hF_cont i).intervalIntegrable 0 s)
      ((hF_cont i).stronglyMeasurableAtFilter volume (nhds s))
      (hF_cont i).continuousAt

/-- **GAP-F05 (Part 3 — Parallel Transport Preserves Orthonormality):**
    Along any smooth unit-speed tangent field `T : ℝ → ℝ³` (`‖T(s)‖² = 1`),
    any two normal vector fields `U₁, U₂` solving Bishop's parallel-transport ODE
    `Uᵢ'(s) = -⟨Uᵢ(s), T'(s)⟩ T(s)` preserve orthogonality to `T` and all mutual
    inner products `⟨U₁(s), U₂(s)⟩ = ⟨U₁(0), U₂(0)⟩` for all `s ∈ ℝ`. -/
theorem parallel_transport_preserves_orthonormality
    (T T' U₁ U₂ : ℝ → Fin 3 → ℝ)
    (hT_unit : ∀ s, dotProduct (T s) (T s) = 1)
    (hT_deriv : ∀ s i, HasDerivAt (fun t => T t i) (T' s i) s)
    (hU₁_deriv : ∀ s i, HasDerivAt (fun t => U₁ t i) (-(dotProduct (U₁ s) (T' s)) * T s i) s)
    (hU₂_deriv : ∀ s i, HasDerivAt (fun t => U₂ t i) (-(dotProduct (U₂ s) (T' s)) * T s i) s)
    (hU₁_perp0 : dotProduct (U₁ 0) (T 0) = 0)
    (hU₂_perp0 : dotProduct (U₂ 0) (T 0) = 0) :
    (∀ s, dotProduct (U₁ s) (T s) = 0) ∧
    (∀ s, dotProduct (U₂ s) (T s) = 0) ∧
    (∀ s, dotProduct (U₁ s) (U₂ s) = dotProduct (U₁ 0) (U₂ 0)) := by
  have hperp : ∀ (U : ℝ → Fin 3 → ℝ),
      (∀ s i, HasDerivAt (fun t => U t i) (-(dotProduct (U s) (T' s)) * T s i) s) →
      dotProduct (U 0) (T 0) = 0 →
      ∀ s, dotProduct (U s) (T s) = 0 := by
    intro U hUd hU0
    have hd : ∀ s, HasDerivAt (fun t => dotProduct (U t) (T t)) 0 s := by
      intro s
      have hterm : ∀ i : Fin 3, HasDerivAt (fun t => U t i * T t i)
          ((-(dotProduct (U s) (T' s)) * T s i) * T s i + U s i * T' s i) s := fun i =>
        (hUd s i).mul (hT_deriv s i)
      have hsum := HasDerivAt.sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => hterm i)
      have hzero :
          (∑ i : Fin 3, ((-(dotProduct (U s) (T' s)) * T s i) * T s i + U s i * T' s i)) = 0 := by
        have h1 : (∑ i : Fin 3, ((-(dotProduct (U s) (T' s)) * T s i) * T s i + U s i * T' s i)) =
            -(dotProduct (U s) (T' s)) * dotProduct (T s) (T s) + dotProduct (U s) (T' s) := by
          simp only [dotProduct, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl (fun i _ => by ring)
        rw [h1, hT_unit s]
        ring
      rw [hzero] at hsum
      simpa [dotProduct] using hsum
    intro s
    have hc := is_const_of_deriv_eq_zero
      (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s 0
    exact hc.trans hU0
  have hU₁_perp := hperp U₁ hU₁_deriv hU₁_perp0
  have hU₂_perp := hperp U₂ hU₂_deriv hU₂_perp0
  have hinner : ∀ s, dotProduct (U₁ s) (U₂ s) = dotProduct (U₁ 0) (U₂ 0) := by
    have hd : ∀ s, HasDerivAt (fun t => dotProduct (U₁ t) (U₂ t)) 0 s := by
      intro s
      have hterm : ∀ i : Fin 3, HasDerivAt (fun t => U₁ t i * U₂ t i)
          ((-(dotProduct (U₁ s) (T' s)) * T s i) * U₂ s i +
            U₁ s i * (-(dotProduct (U₂ s) (T' s)) * T s i)) s := fun i =>
        (hU₁_deriv s i).mul (hU₂_deriv s i)
      have hsum := HasDerivAt.sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => hterm i)
      have hzero :
          (∑ i : Fin 3, ((-(dotProduct (U₁ s) (T' s)) * T s i) * U₂ s i +
            U₁ s i * (-(dotProduct (U₂ s) (T' s)) * T s i))) = 0 := by
        have h1 : (∑ i : Fin 3, ((-(dotProduct (U₁ s) (T' s)) * T s i) * U₂ s i +
            U₁ s i * (-(dotProduct (U₂ s) (T' s)) * T s i))) =
            -(dotProduct (U₁ s) (T' s)) * (∑ i : Fin 3, T s i * U₂ s i) +
            -(dotProduct (U₂ s) (T' s)) * (∑ i : Fin 3, U₁ s i * T s i) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl (fun i _ => by ring)
          · refine Finset.sum_congr rfl (fun i _ => by ring)
        have hsum2 : (∑ i : Fin 3, T s i * U₂ s i) = dotProduct (U₂ s) (T s) := by
          simp only [dotProduct]
          refine Finset.sum_congr rfl (fun i _ => mul_comm _ _)
        have hsum1 : (∑ i : Fin 3, U₁ s i * T s i) = dotProduct (U₁ s) (T s) := rfl
        rw [h1, hsum2, hsum1, hU₁_perp s, hU₂_perp s]
        ring
      rw [hzero] at hsum
      simpa [dotProduct] using hsum
    intro s
    exact is_const_of_deriv_eq_zero
      (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s 0
  exact ⟨hU₁_perp, hU₂_perp, hinner⟩

-- ============================================================================
-- AXIOM AUDIT
-- ============================================================================


end DG26.ProofCategoryAPart2
