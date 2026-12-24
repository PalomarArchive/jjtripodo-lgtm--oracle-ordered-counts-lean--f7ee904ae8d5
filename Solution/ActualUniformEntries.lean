module
public import Solution.NeighborhoodGauge
public import Solution.DerivativeEvalBound
public import Solution.RootInfinity

@[expose] public section

namespace OracleActualChartGauge
open OracleClearedColumns OracleActualMinorPolynomials OracleLocalWronskian OracleBoundedEval
open Matrix Filter Set
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 600000

theorem actual_uniform_entries {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) (r : ℕ) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
    ∀ (u : ℂ), ‖u‖ ≤ 1 → ∀ z w : ∀ b, Fin (n b+1) → ℂ,
     (∀ b i, ((m b).A+u • (m b).B).charpoly.IsRoot (z b i)) →
     (∀ b i, ((m b).C+u • (m b).D).charpoly.IsRoot (w b i)) →
     (∀ e : Fin r → Terms n, ∀ i j, ‖numericMatrix m u z w e i j‖ ≤ B) ∧
     ∀ t : Terms n, ‖termScale m r u z w t‖ ≤ C := by
  classical
  let K : ℝ := 1 + ∑ b : Bool, (2*(∑ i, ∑ j, (‖(m b).A i j‖+‖(m b).B i j‖)) +
    2*(∑ i, ∑ j, (‖(m b).C i j‖+‖(m b).D i j‖)))
  have hK : 1 ≤ K := by
    unfold K
    have h : 0 ≤ ∑ b : Bool, (2*(∑ i, ∑ j, (‖(m b).A i j‖+‖(m b).B i j‖)) +
      2*(∑ i, ∑ j, (‖(m b).C i j‖+‖(m b).D i j‖))) := by positivity
    linarith
  obtain ⟨B,hB,hBe⟩ := mv_eval_family_bounded (fun a : Bool × Fin r => Bpoly (m a.1) r a.2) K
  obtain ⟨L0,hL0,hLe⟩ := mv_eval_family_bounded (fun b : Bool => L (m b)) K
  refine ⟨B,L0^(2*r-1)*Real.exp (2*K),hB,by positivity,?_⟩
  intro u hu z w hp hq
  have hz (b : Bool) (i : Fin (n b+1)) : ‖z b i‖ ≤ K := by
    have h := OracleRootBounds.affine_root_bound (m b).A (m b).B u (z b i) (hp b i)
    have hs : (∑ i, ∑ j, (‖(m b).A i j‖+‖(m b).B i j‖)) * (1+‖u‖) ≤
      2*(∑ i, ∑ j, (‖(m b).A i j‖+‖(m b).B i j‖)) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hb : 2*(∑ i, ∑ j, (‖(m b).A i j‖+‖(m b).B i j‖)) +
      2*(∑ i, ∑ j, (‖(m b).C i j‖+‖(m b).D i j‖)) ≤ K-1 := by
      unfold K
      rw [add_sub_cancel_left]
      exact Finset.single_le_sum (f := fun b : Bool => (2*(∑ i, ∑ j, (‖(m b).A i j‖+‖(m b).B i j‖)) +
        2*(∑ i, ∑ j, (‖(m b).C i j‖+‖(m b).D i j‖)))) (fun j _ => by positivity) (Finset.mem_univ b)
    have hc : 0 ≤ 2*(∑ i, ∑ j, (‖(m b).C i j‖+‖(m b).D i j‖)) := by positivity
    linarith [h.trans hs]
  have hw (b : Bool) (i : Fin (n b+1)) : ‖w b i‖ ≤ K := by
    have h := OracleRootBounds.affine_root_bound (m b).C (m b).D u (w b i) (hq b i)
    have hs : (∑ i, ∑ j, (‖(m b).C i j‖+‖(m b).D i j‖)) * (1+‖u‖) ≤
      2*(∑ i, ∑ j, (‖(m b).C i j‖+‖(m b).D i j‖)) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hb : 2*(∑ i, ∑ j, (‖(m b).A i j‖+‖(m b).B i j‖)) +
      2*(∑ i, ∑ j, (‖(m b).C i j‖+‖(m b).D i j‖)) ≤ K-1 := by
      unfold K
      rw [add_sub_cancel_left]
      exact Finset.single_le_sum (f := fun b : Bool => (2*(∑ i, ∑ j, (‖(m b).A i j‖+‖(m b).B i j‖)) +
        2*(∑ i, ∑ j, (‖(m b).C i j‖+‖(m b).D i j‖)))) (fun j _ => by positivity) (Finset.mem_univ b)
    have hc : 0 ≤ 2*(∑ i, ∑ j, (‖(m b).A i j‖+‖(m b).B i j‖)) := by positivity
    linarith [h.trans hs]
  have hpt (t : Terms n) (i : Fin 3) : ‖OraclePairPolynomial.point3 u (z t.1 t.2.1) (w t.1 t.2.2) i‖ ≤ K := by
    fin_cases i
    · exact hu.trans hK
    · exact hz _ _
    · exact hw _ _
  refine ⟨fun e i j => hBe (⟨(e j).1,i⟩) _ (hpt (e j)),?_⟩
  intro t
  unfold termScale scale
  rw [div_eq_mul_inv,← Complex.exp_neg]
  exact scaled_exp_norm_bound _ _ _ _ _ (hLe t.1 _ (hpt t))
    ((norm_add_le _ _).trans (by linarith [hz t.1 t.2.1,hw t.1 t.2.2]))

#print axioms actual_uniform_entries
end
end OracleActualChartGauge
