module
public import Solution.NeighborhoodGauge
public import Solution.MaximalMinor

@[expose] public section

namespace OracleActualChartGauge
open OracleClearedColumns OracleActualMinorPolynomials OracleLocalWronskian OracleSpectral
open Matrix Filter Set
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 600000

theorem diffF_analytic {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) :
    AnalyticOnNhd ℂ (diffF m) univ := by
  intro u _
  exact (pairExpRead_analytic (m false).α (m false).A (m false).B (m false).C (m false).D u).sub
    (pairExpRead_analytic (m true).α (m true).A (m true).B (m true).C (m true).D u)

theorem actual_T1_nonzero {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) (hF : diffF m ≠ 0)
    (hLarge : ∀ᶠ x : ℝ in atTop, ∃ z w : ∀ b, Fin (n b+1) → ℂ,
      (∀ b, Function.Injective (z b)) ∧ (∀ b, Function.Injective (w b)) ∧
      (∀ b i, ((m b).A+(x:ℂ) • (m b).B).charpoly.IsRoot (z b i)) ∧
      (∀ b i, ((m b).C+(x:ℂ) • (m b).D).charpoly.IsRoot (w b i)) ∧
      (∀ e : Fin 1 → Terms n, ((numericMatrix m (x:ℂ) z w e).det).im = 0)) :
    Tpoly m 1 1 ≠ 0 := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp hLarge
  obtain ⟨x,hx,hfx⟩ := OracleMaximalMinor.real_large_nonzero (diffF m) (diffF_analytic m) hF B
  obtain ⟨z,w,hz,hw,hp,hq,hr⟩ := hB x hx.le
  intro hT
  have he := Tpoly_eval m (x:ℂ) z w hz hw hp hq 1 1
  rw [hT,Polynomial.eval_zero] at he
  have hs : ∑ e : Fin 1 → Terms n, (numericMatrix m (x:ℂ) z w e).det ^2 = 0 := by
    simpa using he.symm
  have hd := OracleMaximalMinor.complex_real_sum_sq_zero (fun e : Fin 1 → Terms n =>
    (numericMatrix m (x:ℂ) z w e).det) hr hs
  apply hfx
  rw [diffF_sum m z w _ hz hw hp hq]
  apply Finset.sum_eq_zero
  intro t _
  have hh := hd (fun _ => t)
  rw [Matrix.det_fin_one] at hh
  change MvPolynomial.eval (OraclePairPolynomial.point3 (x:ℂ) (z t.1 t.2.1) (w t.1 t.2.2))
    (Bpoly (m t.1) 1 0) = 0 at hh
  rw [Bpoly_eval_point _ 1 0 _ _ _ (full_den m _ _ _ hz hw hp hq t)] at hh
  have hv : jetValue (m t.1) 0 (x:ℂ) (z t.1 t.2.1) (w t.1 t.2.2) = 0 :=
    (mul_eq_zero.mp hh).resolve_right (scale_nonzero _ _ _ _ _ (full_den m _ _ _ hz hw hp hq t))
  have hF0 : F (m t.1) (x:ℂ) (z t.1 t.2.1) (w t.1 t.2.2) = 0 := by
    simpa [jetValue,F,OraclePolynomialCutoff.numeratorIterate] using hv
  rw [hF0,mul_zero]

theorem actual_rank_card_zero {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) (r : ℕ)
    (hr : Fintype.card (Terms n) < r) (u : ℂ) (z w : ∀ b, Fin (n b+1) → ℂ)
    (e : Fin r → Terms n) : (numericMatrix m u z w e).det = 0 := by
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt e (by simpa using hr)
  apply Matrix.det_zero_of_column_eq hij
  intro k
  change MvPolynomial.eval (OraclePairPolynomial.point3 u (z (e i).1 (e i).2.1) (w (e i).1 (e i).2.2)) (Bpoly (m (e i).1) r k) =
    MvPolynomial.eval (OraclePairPolynomial.point3 u (z (e j).1 (e j).2.1) (w (e j).1 (e j).2.2)) (Bpoly (m (e j).1) r k)
  rw [he]

#print axioms diffF_analytic
#print axioms actual_T1_nonzero
#print axioms actual_rank_card_zero
end
end OracleActualChartGauge
