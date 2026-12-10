import TheoremStatements
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Complete Formal Proof of `GlobalPeriodicityEquiv_Statement` (DG-26)

Proves `DG26.TheoremStatements.GlobalPeriodicityEquiv_Statement` in full against
the immutable sealed `TheoremStatements.lean` (`Statements/`), with zero `sorry`, zero `admit`,
and zero custom `axiom`.
-/

namespace DG26.ProofPeriodicity

open DG26.TheoremStatements

private lemma frenetMatrix_transpose (κ τ : ℝ) :
    (frenetMatrix κ τ).transpose = -frenetMatrix κ τ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frenetMatrix]

private lemma hasDerivAt_matrix_entry {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {M : Matrix (Fin 3) (Fin 3) ℝ} {s : ℝ}
    (h : HasDerivAt F M s) (i j : Fin 3) :
    HasDerivAt (fun t => F t i j) (M i j) s :=
  hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j

/-- Complete proof of `DG26.TheoremStatements.GlobalPeriodicityEquiv_Statement`:
    endpoint closure (`F(L) = F(0) ∧ γ(L) = γ(0)`) is equivalent to global
    `L`-periodicity on all of `ℝ` for every normalized Frenet-Serret solution. -/
theorem global_periodicity_equiv : GlobalPeriodicityEquiv_Statement := by
  intro L D γ F hsol
  rcases hsol with ⟨hF0, hγ0, hSO3, hFderiv, hγderiv⟩
  constructor
  · intro ⟨hFclosed, hγclosed⟩
    -- Step 1: Show G(s) = F(s + L) * F(s)^T is constant (derivative = 0 everywhere).
    have hGconst : ∀ s i j, (F (s + L) * (F s).transpose) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      have hGderiv0 : ∀ i j s,
          HasDerivAt (fun t => (F (t + L) * (F t).transpose) i j) 0 s := by
        intro i j s
        have hshift : HasDerivAt (fun t : ℝ => t + L) 1 s := by
          simpa using (hasDerivAt_id s).add_const L
        have hterm : ∀ k : Fin 3,
            HasDerivAt (fun t => F (t + L) i k * F t j k)
              ((F (s + L) * frenetMatrix (D.κ (s + L)) (D.τ (s + L))) i k * F s j k +
                F (s + L) i k * (F s * frenetMatrix (D.κ s) (D.τ s)) j k) s := by
          intro k
          have h1 : HasDerivAt (fun t => F (t + L) i k)
              ((F (s + L) * frenetMatrix (D.κ (s + L)) (D.τ (s + L))) i k) s := by
            simpa using (hasDerivAt_matrix_entry (hFderiv (s + L)) i k).comp s hshift
          exact h1.mul (hasDerivAt_matrix_entry (hFderiv s) j k)
        have hsum : HasDerivAt
            (fun t => ∑ k : Fin 3, F (t + L) i k * F t j k)
            (∑ k : Fin 3,
              ((F (s + L) * frenetMatrix (D.κ (s + L)) (D.τ (s + L))) i k * F s j k +
                F (s + L) i k * (F s * frenetMatrix (D.κ s) (D.τ s)) j k)) s := by
          simpa using HasDerivAt.sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin 3))) => hterm k)
        have hzero :
            (∑ k : Fin 3,
              ((F (s + L) * frenetMatrix (D.κ (s + L)) (D.τ (s + L))) i k * F s j k +
                F (s + L) i k * (F s * frenetMatrix (D.κ s) (D.τ s)) j k)) = 0 := by
          have h1 :
              (∑ k : Fin 3,
                ((F (s + L) * frenetMatrix (D.κ (s + L)) (D.τ (s + L))) i k * F s j k +
                  F (s + L) i k * (F s * frenetMatrix (D.κ s) (D.τ s)) j k)) =
              ((F (s + L) * frenetMatrix (D.κ (s + L)) (D.τ (s + L))) * (F s).transpose +
                F (s + L) * (F s * frenetMatrix (D.κ s) (D.τ s)).transpose) i j := by
            simp [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_add_distrib]
            congr! 3
            ring
          rw [h1, D.hκ_periodic s, D.hτ_periodic s, Matrix.transpose_mul, frenetMatrix_transpose]
          have hmat :
              F (s + L) * frenetMatrix (D.κ s) (D.τ s) * (F s).transpose +
                F (s + L) * (-frenetMatrix (D.κ s) (D.τ s) * (F s).transpose) = 0 := by
            simp [Matrix.mul_assoc]
          rw [hmat]
          rfl
        rw [hzero] at hsum
        simpa [Matrix.mul_apply, Matrix.transpose_apply] using hsum
      intro s i j
      have hconst := is_const_of_deriv_eq_zero
        (fun t => (hGderiv0 i j t).differentiableAt)
        (fun t => (hGderiv0 i j t).deriv) s 0
      have h0 : (F (0 + L) * (F 0).transpose) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
        have hFL : F L = 1 := by simpa [FrameClosed, hF0] using hFclosed
        simp [hFL, hF0]
      exact hconst.trans h0
    -- Step 2: Deduce F(s + L) = F(s) for all s ∈ ℝ.
    have hFper : ∀ s, F (s + L) = F s := by
      intro s
      have hGeq : F (s + L) * (F s).transpose = 1 := by
        ext i j; exact hGconst s i j
      rw [← Matrix.mul_one (F (s + L)), ← (hSO3 s).1, ← Matrix.mul_assoc, hGeq, Matrix.one_mul]
    -- Step 3: Deduce γ(s + L) = γ(s) for all s ∈ ℝ via d/ds (γ(s+L) - γ(s)) = 0.
    have hγper : ∀ s, γ (s + L) = γ s := by
      intro s
      ext i
      have hd : ∀ t, HasDerivAt (fun u => γ (u + L) i - γ u i) 0 t := by
        intro t
        have hshift : HasDerivAt (fun u : ℝ => u + L) 1 t := by
          simpa using (hasDerivAt_id t).add_const L
        have h1 : HasDerivAt (fun u => γ (u + L) i) (F (t + L) i 0) t := by
          have hc := (hγderiv (t + L) i).comp t hshift
          simpa using hc
        have hsub := h1.sub (hγderiv t i)
        simpa [hFper t] using hsub
      have hconst := is_const_of_deriv_eq_zero
        (fun t => (hd t).differentiableAt)
        (fun t => (hd t).deriv) s 0
      have h0 : γ (0 + L) i - γ 0 i = 0 := by
        have hγL : γ L i = γ 0 i := congrFun hγclosed i
        simp [hγL]
      linarith
    intro s
    exact ⟨hFper s, hγper s⟩
  · intro hper
    rcases hper 0 with ⟨hF, hγ⟩
    exact ⟨by simpa [FrameClosed] using hF, by simpa [PositionClosed] using hγ⟩


end DG26.ProofPeriodicity
