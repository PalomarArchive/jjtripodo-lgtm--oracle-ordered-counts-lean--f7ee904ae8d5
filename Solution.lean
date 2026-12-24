module
public import Solution.ModelCombined
public import Solution.SwitchComplete

@[expose] public section
namespace OracleActualRay
open MeasureTheory Matrix OracleTiltedPath OracleSpectral OracleClearedColumns
open OracleActualMinorPolynomials OraclePencilRegularity OracleActualChartGauge
open scoped BigOperators Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {n s : ℕ}

def modelDims (n s : ℕ) (b : Bool) : ℕ := if b then s else n

def modelFamily (m : Model (Fin (n+1))) (m' : Model (Fin (s+1))) (h1 h2 : ℝ) :
    ∀ b, PencilPair (modelDims n s b)
  | false => modelPencil m h1 h2
  | true => modelPencil m' h1 h2

theorem modelPencil_realDiagonal (m : Model (Fin (n+1))) (h1 h2 : ℝ)
    (hh1 : 0<h1) (hh2 : 0<h2) (hd1 : Function.Injective m.d1) (hd2 : Function.Injective m.d2) :
    ∃ A C : Matrix (Fin (n+1)) (Fin (n+1)) ℝ,
      ∃ dB dD : Fin (n+1) → ℝ,
        (modelPencil m h1 h2).A = A.map Complex.ofReal ∧
        (modelPencil m h1 h2).C = C.map Complex.ofReal ∧
        (modelPencil m h1 h2).B = (Matrix.diagonal dB).map Complex.ofReal ∧
        (modelPencil m h1 h2).D = (Matrix.diagonal dD).map Complex.ofReal ∧
        Function.Injective dB ∧ Function.Injective dD := by
  refine ⟨m.t1 • (Matrix.of m.Q1+(-1:ℝ) • Matrix.diagonal m.d1),
    m.t2 • (Matrix.of m.Q2+(-1:ℝ) • Matrix.diagonal m.d2),
    fun i => m.t1*h1*m.d1 i,fun i => m.t2*h2*m.d2 i,rfl,rfl,
    modelPencil_B m h1 h2,modelPencil_D m h1 h2,
    modelPencil_B_injective m h1 hh1 hd1,modelPencil_D_injective m h2 hh2 hd2⟩

theorem modelFamily_realDiagonal (m : Model (Fin (n+1))) (m' : Model (Fin (s+1))) (h1 h2 : ℝ)
    (hh1 : 0<h1) (hh2 : 0<h2)
    (hd1 : Function.Injective m.d1) (hd2 : Function.Injective m.d2)
    (hd1' : Function.Injective m'.d1) (hd2' : Function.Injective m'.d2) :
    RealDiagonalPencils (modelFamily m m' h1 h2) := by
  intro b
  cases b
  · exact modelPencil_realDiagonal m h1 h2 hh1 hh2 hd1 hd2
  · exact modelPencil_realDiagonal m' h1 h2 hh1 hh2 hd1' hd2'

theorem modelFamily_realData (m : Model (Fin (n+1))) (m' : Model (Fin (s+1))) (h1 h2 : ℝ)
    (hd : RealDiagonalPencils (modelFamily m m' h1 h2)) :
    ∀ b, RealData (modelFamily m m' h1 h2 b) := by
  apply realData_of_diagonal _ hd
  intro b i
  cases b <;> simp [modelFamily,modelPencil]

theorem modelFamily_diff (m : Model (Fin (n+1))) (m' : Model (Fin (s+1))) (h1 h2 : ℝ) :
    diffF (modelFamily m m' h1 h2) = rayDifference m m' h1 h2 := rfl

theorem modelFamily_card (N : ℕ) (hn : n+1≤N) (hs : s+1≤N) :
    Fintype.card (Terms (modelDims n s)) ≤ 2*N^2 := by
  change Fintype.card (Σ b : Bool, Fin (modelDims n s b+1) × Fin (modelDims n s b+1)) ≤ _
  rw [Fintype.card_sigma,Fintype.sum_bool]
  simp only [Fintype.card_prod,Fintype.card_fin,modelDims,Bool.false_eq_true,ite_false,ite_true]
  have h1 := Nat.mul_le_mul hn hn
  have h2 := Nat.mul_le_mul hs hs
  rw [pow_two]
  omega


theorem modelFamily_cap (m : Model (Fin (n+1))) (m' : Model (Fin (s+1))) (N : ℕ)
    (hn : n+1≤N) (hs : s+1≤N) (h1 h2 : ℝ) (hh1 : 0<h1) (hh2 : 0<h2)
    (hd1 : Function.Injective m.d1) (hd2 : Function.Injective m.d2)
    (hd1' : Function.Injective m'.d1) (hd2' : Function.Injective m'.d2)
    (hf : rayDifference m m' h1 h2 ≠ 0) :
    analyticOrderNatAt (rayDifference m m' h1 h2) 0 ≤ countCutoff N := by
  let p := modelFamily m m' h1 h2
  have hd : RealDiagonalPencils p := modelFamily_realDiagonal m m' h1 h2 hh1 hh2 hd1 hd2 hd1' hd2'
  have hreal := modelFamily_realData m m' h1 h2 hd
  have hdim (b : Bool) : modelDims n s b ≤ N-1 := by
    cases b <;> simp [modelDims] <;> omega
  have hf' : diffF p ≠ 0 := by simpa [p, modelFamily_diff] using hf
  have hc := actual_cutoff_cap p hd hreal (N-1) (2*N^2) hdim (modelFamily_card N hn hs) hf'
  rw [modelFamily_diff] at hc
  have he : (2*N^2-1 + (2*N^2)*(2*(2*N^2)-1)*(N-1+(N-1))) = countCutoff N := by
    unfold countCutoff
    have h1 : 2*(2*N^2)=4*N^2 := by ring
    rw [h1,← two_mul]
    congr 1
    ring
  rw [he] at hc
  exact hc

theorem all_countCoeff_of_finite
    (m : Model (Fin (n+1))) (m' : Model (Fin (s+1))) (N : ℕ) (hn : n+1≤N) (hs : s+1≤N)
    (hd1 : Function.Injective m.d1) (hd2 : Function.Injective m.d2)
    (hd1' : Function.Injective m'.d1) (hd2' : Function.Injective m'.d2)
    (hfinite : ∀ k : ℕ×ℕ, k.1+k.2≤countCutoff N → countCoeff m k=countCoeff m' k) :
    ∀ k : ℕ×ℕ, countCoeff m k=countCoeff m' k := by
  apply all_countCoeff_of_finite_and_ray_cap m m' (countCutoff N) hfinite
  intro h hh hf
  exact modelFamily_cap m m' N hn hs h 1 hh zero_lt_one hd1 hd2 hd1' hd2' hf

theorem all_realCountMass_of_finite
    (m : Model (Fin (n+1))) (m' : Model (Fin (s+1))) (N : ℕ) (hn : n+1≤N) (hs : s+1≤N)
    (hd1 : Function.Injective m.d1) (hd2 : Function.Injective m.d2)
    (hd1' : Function.Injective m'.d1) (hd2' : Function.Injective m'.d2)
    (hfinite : ∀ k : ℕ×ℕ, k.1+k.2≤countCutoff N → countCoeff m k=countCoeff m' k) :
    ∀ k : Fin 2 →₀ ℕ, OracleBox.realCountMass (latent m) k = OracleBox.realCountMass (latent m') k := by
  intro k
  have h := all_countCoeff_of_finite m m' N hn hs hd1 hd2 hd1' hd2' hfinite (k 0,k 1)
  have he : OraclePoissonMoments.pairCounts (k 0) (k 1) = k := by
    ext i
    fin_cases i <;> simp [OraclePoissonMoments.pairCounts_zero,OraclePoissonMoments.pairCounts_one]
  simpa only [countCoeff,he] using h

open OraclePoissonMoments OracleCompleteInverse

/-- Literal homogeneous generator reconstruction from finitely many count entries. -/
theorem generator_homogeneous_finite_exact
    (N : ℕ) (hn : n+1≤N) (hs : s+1≤N)
    (t1 t2 : ℝ) (ht1 : 0<t1) (ht2 : 0<t2)
    (Q : Fin (n+1) → Fin (n+1) → ℝ) (Q' : Fin (s+1) → Fin (s+1) → ℝ)
    (hQ : ∀ i j, i ≠ j → 0 ≤ Q i j) (hQ' : ∀ i j, i ≠ j → 0 ≤ Q' i j)
    (hr : ∀ i, ∑ j, Q i j = 0) (hr' : ∀ i, ∑ j, Q' i j = 0)
    (d : Fin (n+1) → ℝ) (d' : Fin (s+1) → ℝ) (hd : Function.Injective d) (hd' : Function.Injective d')
    (hd0 : ∀ i, 0 ≤ d i) (hd0' : ∀ i, 0 ≤ d' i)
    (α : Fin (n+1) → ℝ) (α' : Fin (s+1) → ℝ) (hα : ∀ i, 0 < α i) (hα' : ∀ i, 0 < α' i)
    (hcount : ∀ k : ℕ×ℕ, k.1+k.2≤countCutoff N →
      generatorCountMass Q d α t1 t2 (pairCounts k.1 k.2) =
      generatorCountMass Q' d' α' t1 t2 (pairCounts k.1 k.2)) :
    ∃ e : Fin (n+1) ≃ Fin (s+1), (∀ i, d i=d' (e i) ∧ α i=α' (e i)) ∧
      ∀ i j, Q i j=Q' (e i) (e j) := by
  let m : Model (Fin (n+1)) := ⟨Q,Q,d,d,α,t1,t2,hQ,hQ,hr,hr,hd0,hd0,fun i => (hα i).le,ht1,ht2⟩
  let m' : Model (Fin (s+1)) := ⟨Q',Q',d',d',α',t1,t2,hQ',hQ',hr',hr',hd0',hd0',fun i => (hα' i).le,ht1,ht2⟩
  have hf : ∀ k : ℕ×ℕ, k.1+k.2≤countCutoff N → countCoeff m k=countCoeff m' k := hcount
  exact generator_homogeneous_exact t1 t2 ht1 ht2 Q Q' hQ hQ' hr hr' d d' hd hd' hd0 hd0' α α' hα hα'
    (all_realCountMass_of_finite m m' N hn hs hd hd hd' hd' hf)

#print axioms modelFamily_realDiagonal
#print axioms modelFamily_realData
#print axioms modelFamily_card
#print axioms modelFamily_cap
#print axioms all_countCoeff_of_finite
#print axioms all_realCountMass_of_finite
#print axioms generator_homogeneous_finite_exact
end
end OracleActualRay

namespace OracleActualRay
open MeasureTheory OraclePoissonMoments OraclePhysicalReverse OracleCompleteInverse
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n s : ℕ}

theorem generator_switch_finite_countMass
    (N : ℕ) (hn : n+1≤N) (hs : s+1≤N)
    (t1 t2 : ℝ) (ht1 : 0<t1) (ht2 : 0<t2)
    (Q1 Q2 : Fin (n+1) → Fin (n+1) → ℝ) (Q1' Q2' : Fin (s+1) → Fin (s+1) → ℝ)
    (hQ1 : ∀ i j, i ≠ j → 0 ≤ Q1 i j) (hQ2 : ∀ i j, i ≠ j → 0 ≤ Q2 i j)
    (hQ1' : ∀ i j, i ≠ j → 0 ≤ Q1' i j) (hQ2' : ∀ i j, i ≠ j → 0 ≤ Q2' i j)
    (hr1 : ∀ i, ∑ j, Q1 i j = 0) (hr2 : ∀ i, ∑ j, Q2 i j = 0)
    (hr1' : ∀ i, ∑ j, Q1' i j = 0) (hr2' : ∀ i, ∑ j, Q2' i j = 0)
    (d1 d2 : Fin (n+1) → ℝ) (d1' d2' : Fin (s+1) → ℝ)
    (hd1 : Function.Injective d1) (hd2 : Function.Injective d2)
    (hd1' : Function.Injective d1') (hd2' : Function.Injective d2')
    (hd10 : ∀ i, 0 ≤ d1 i) (hd20 : ∀ i, 0 ≤ d2 i)
    (hd10' : ∀ i, 0 ≤ d1' i) (hd20' : ∀ i, 0 ≤ d2' i)
    (π : Fin (n+1) → ℝ) (π' : Fin (s+1) → ℝ) (hπ : ∀ i, 0≤π i) (hπ' : ∀ i, 0≤π' i)
    (hcount : ∀ k : Fin 2 →₀ ℕ, k 0+k 1≤countCutoff N →
       switchCountMass Q1 Q2 d1 d2 π t1 t2 k = switchCountMass Q1' Q2' d1' d2' π' t1 t2 k) :
    ∀ k : Fin 2 →₀ ℕ, switchCountMass Q1 Q2 d1 d2 π t1 t2 k = switchCountMass Q1' Q2' d1' d2' π' t1 t2 k := by
  let m : Model (Fin (n+1)) := ⟨Q1,Q2,d1,d2,π,t1,t2,hQ1,hQ2,hr1,hr2,hd10,hd20,hπ,ht1,ht2⟩
  let m' : Model (Fin (s+1)) := ⟨Q1',Q2',d1',d2',π',t1,t2,hQ1',hQ2',hr1',hr2',hd10',hd20',hπ',ht1,ht2⟩
  have hf : ∀ k : ℕ×ℕ, k.1+k.2≤countCutoff N → countCoeff m k=countCoeff m' k := by
    intro k hk
    apply hcount (pairCounts k.1 k.2)
    simpa only [pairCounts_zero,pairCounts_one] using hk
  exact all_realCountMass_of_finite m m' N hn hs hd1 hd2 hd1' hd2' hf

theorem generator_switch_finite_exact
    (N : ℕ) (hn : n+1≤N) (hs : s+1≤N)
    (t1 t2 : ℝ) (ht1 : 0<t1) (ht2 : 0<t2)
    (Q1 Q2 : Fin (n+1) → Fin (n+1) → ℝ) (Q1' Q2' : Fin (s+1) → Fin (s+1) → ℝ)
    (hQ1 : ∀ i j, i ≠ j → 0 ≤ Q1 i j) (hQ2 : ∀ i j, i ≠ j → 0 ≤ Q2 i j)
    (hQ1' : ∀ i j, i ≠ j → 0 ≤ Q1' i j) (hQ2' : ∀ i j, i ≠ j → 0 ≤ Q2' i j)
    (hr1 : ∀ i, ∑ j, Q1 i j = 0) (hr2 : ∀ i, ∑ j, Q2 i j = 0)
    (hr1' : ∀ i, ∑ j, Q1' i j = 0) (hr2' : ∀ i, ∑ j, Q2' i j = 0)
    (d1 d2 : Fin (n+1) → ℝ) (d1' d2' : Fin (s+1) → ℝ)
    (hd1 : Function.Injective d1) (hd2 : Function.Injective d2)
    (hd1' : Function.Injective d1') (hd2' : Function.Injective d2')
    (hd10 : ∀ i, 0 ≤ d1 i) (hd20 : ∀ i, 0 ≤ d2 i)
    (hd10' : ∀ i, 0 ≤ d1' i) (hd20' : ∀ i, 0 ≤ d2' i)
    (π : Fin (n+1) → ℝ) (π' : Fin (s+1) → ℝ) (hπ : ∀ i, 0<π i) (hπ' : ∀ i, 0<π' i)
    (hst : ∀ i, ∑ j, π j * Q1 j i = 0) (hst' : ∀ i, ∑ j, π' j * Q1' j i = 0)
    (hcount : ∀ k : Fin 2 →₀ ℕ, k 0+k 1≤countCutoff N →
       switchCountMass Q1 Q2 d1 d2 π t1 t2 k = switchCountMass Q1' Q2' d1' d2' π' t1 t2 k) :
    ∃ e : Fin (n+1) ≃ Fin (s+1), (∀ i,d1 i=d1' (e i) ∧ d2 i=d2' (e i) ∧ π i=π' (e i)) ∧
      (∀ i j,Q1 i j=Q1' (e i) (e j)) ∧ ∀ i j,Q2 i j=Q2' (e i) (e j) := by
  exact generator_switch_exact t1 t2 ht1 ht2 Q1 Q2 Q1' Q2' hQ1 hQ2 hQ1' hQ2'
    hr1 hr2 hr1' hr2' d1 d2 d1' d2' hd1 hd2 hd1' hd2' hd10 hd20 hd10' hd20' π π' hπ hπ' hst hst'
    (generator_switch_finite_countMass N hn hs t1 t2 ht1 ht2 Q1 Q2 Q1' Q2' hQ1 hQ2 hQ1' hQ2'
      hr1 hr2 hr1' hr2' d1 d2 d1' d2' hd1 hd2 hd1' hd2' hd10 hd20 hd10' hd20' π π'
      (fun i => (hπ i).le) (fun i => (hπ' i).le) hcount)

theorem generator_downstream_finite_exact
    (N : ℕ) (hn : n+1≤N) (hs : s+1≤N)
    (t1 t2 : ℝ) (ht1 : 0<t1) (ht2 : 0<t2)
    (Q1 Q2 : Fin (n+1) → Fin (n+1) → ℝ) (Q1' Q2' : Fin (s+1) → Fin (s+1) → ℝ)
    (hQ1 : ∀ i j, i ≠ j → 0 ≤ Q1 i j) (hQ2 : ∀ i j, i ≠ j → 0 ≤ Q2 i j)
    (hQ1' : ∀ i j, i ≠ j → 0 ≤ Q1' i j) (hQ2' : ∀ i j, i ≠ j → 0 ≤ Q2' i j)
    (hr1 : ∀ i, ∑ j, Q1 i j = 0) (hr2 : ∀ i, ∑ j, Q2 i j = 0)
    (hr1' : ∀ i, ∑ j, Q1' i j = 0) (hr2' : ∀ i, ∑ j, Q2' i j = 0)
    (d1 d2 : Fin (n+1) → ℝ) (d1' d2' : Fin (s+1) → ℝ)
    (hd1 : Function.Injective d1) (hd2 : Function.Injective d2)
    (hd1' : Function.Injective d1') (hd2' : Function.Injective d2')
    (hd10 : ∀ i, 0 ≤ d1 i) (hd20 : ∀ i, 0 ≤ d2 i)
    (hd10' : ∀ i, 0 ≤ d1' i) (hd20' : ∀ i, 0 ≤ d2' i)
    (π : Fin (n+1) → ℝ) (π' : Fin (s+1) → ℝ) (hπ : ∀ i, 0<π i) (hπ' : ∀ i, 0<π' i)
    (hcount : ∀ k : Fin 2 →₀ ℕ, k 0+k 1≤countCutoff N →
       switchCountMass Q1 Q2 d1 d2 π t1 t2 k = switchCountMass Q1' Q2' d1' d2' π' t1 t2 k) :
    ∃ e : Fin (n+1) ≃ Fin (s+1), (∀ i,d1 i=d1' (e i) ∧ d2 i=d2' (e i)) ∧
      ∀ i j,Q2 i j=Q2' (e i) (e j) := by
  exact generator_downstream_exact t1 t2 ht1 ht2 Q1 Q2 Q1' Q2' hQ1 hQ2 hQ1' hQ2'
    hr1 hr2 hr1' hr2' d1 d2 d1' d2' hd1 hd2 hd1' hd2' hd10 hd20 hd10' hd20' π π' hπ hπ'
    (generator_switch_finite_countMass N hn hs t1 t2 ht1 ht2 Q1 Q2 Q1' Q2' hQ1 hQ2 hQ1' hQ2'
      hr1 hr2 hr1' hr2' d1 d2 d1' d2' hd1 hd2 hd1' hd2' hd10 hd20 hd10' hd20' π π'
      (fun i => (hπ i).le) (fun i => (hπ' i).le) hcount)

#print axioms generator_switch_finite_countMass
#print axioms generator_switch_finite_exact
#print axioms generator_downstream_finite_exact
end
end OracleActualRay
