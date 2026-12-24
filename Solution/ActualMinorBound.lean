module
public import Solution.NeighborhoodGauge
public import Solution.CoefficientBound
public import Solution.OrderDetBound

@[expose] public section

namespace OracleActualChartGauge
open OracleClearedColumns OracleActualMinorPolynomials OracleLocalWronskian OracleCoefficientBound OracleDetBound
open Matrix Filter Set
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 600000

theorem actual_minor_bound {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) (r : ℕ)
    (hr : 0 < r) (u : ℂ) (z w : ∀ b, Fin (n b+1) → ℂ)
    (hL : allDen m u z w) (hf : diffF m u ≠ 0)
    (C B S D : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B) (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hreplace : ∀ e j, ratio (termJet m r u z w) (jet r (diffF m) u) e j ≠ 0 →
      ‖((termJet m r u z w).submatrix id e).det‖ ≤
      C * ‖(((termJet m r u z w).submatrix id e).updateCol j (jet r (diffF m) u)).det‖)
    (hentry : ∀ e : Fin r → Terms n, ∀ i j, ‖numericMatrix m u z w e i j‖ ≤ B)
    (hscale : ∀ t : Terms n, ‖termScale m r u z w t‖ ≤ S)
    (hderiv : ∀ k : Fin r, ‖iteratedDeriv k.val (diffF m) u‖ ≤ D)
    (e : Fin r → Terms n) :
    ‖(numericMatrix m u z w e).det‖ ≤ C * ((Fintype.card (Equiv.Perm (Fin r)) : ℝ) * (S * D * B^(r-1))) := by
  by_cases hdet : (numericMatrix m u z w e).det = 0
  · rw [hdet,norm_zero]; positivity
  let A := (termJet m r u z w).submatrix id e
  let v := jet r (diffF m) u
  have hA : A.det ≠ 0 := fun h => hdet ((numeric_det_zero_iff m r u z w hL e).mpr h)
  have hv : v ≠ 0 := by
    intro h
    have hh := congrFun h (⟨0,hr⟩ : Fin r)
    exact hf (by simpa [v,jet] using hh)
  obtain ⟨j,hj⟩ : ∃ j : Fin r, coeff A v j ≠ 0 := by
    by_contra! h
    have he : coeff A v = 0 := funext h
    have hh := coeff_solve A v hA
    rw [he,Matrix.mulVec_zero] at hh
    exact hv hh.symm
  let s : Fin r → ℂ := fun j => termScale m r u z w (e j)
  have hn : numericMatrix m u z w e = scaleCols s A := numeric_scaled m r u z w hL e
  rw [hn]
  have hb := scaled_replacement_one_col_bound s A j v C (S*D) B hC
    (mul_nonneg hS hD) hB (hreplace e j hj)
    (fun i => by
      rw [norm_mul]
      exact mul_le_mul (hscale (e j)) (hderiv i) (norm_nonneg _) hS)
    (fun i k _ => by rw [← hn]; exact hentry e i k)
  simpa using hb

#print axioms actual_minor_bound
end
end OracleActualChartGauge
