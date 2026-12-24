module
public import Solution.NeighborhoodGauge
public import Solution.MaximalMinor
public import Solution.CoefficientBound

@[expose] public section

namespace OracleActualChartGauge
open OracleClearedColumns OracleActualMinorPolynomials OracleLocalWronskian
open Matrix Filter Set
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 600000

theorem actual_uniform_replacement {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) (r : ℕ)
    (hr : 0 < r) {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X]
    (u : X → ℂ) (hu : Continuous u) (z w : X → ∀ b, Fin (n b+1) → ℂ)
    (hz : ∀ x b, Function.Injective (z x b)) (hw : ∀ x b, Function.Injective (w x b))
    (hp : ∀ x b i, ((m b).A+u x • (m b).B).charpoly.IsRoot (z x b i))
    (hq : ∀ x b i, ((m b).C+u x • (m b).D).charpoly.IsRoot (w x b i))
    (he : ∀ x, ∃ e : Fin r → Terms n, (numericMatrix m (u x) (z x) (w x) e).det ≠ 0)
    (hb : ∀ u : ℂ, ∀ z w : ∀ b, Fin (n b+1) → ℂ,
      (∀ b, Function.Injective (z b)) → (∀ b, Function.Injective (w b)) →
      (∀ b i, ((m b).A+u • (m b).B).charpoly.IsRoot (z b i)) →
      (∀ b i, ((m b).C+u • (m b).D).charpoly.IsRoot (w b i)) →
      ∀ E : Fin (r+1) → Terms n, (numericMatrix m u z w E).det = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x e j,
      OracleCoefficientBound.ratio (termJet m r (u x) (z x) (w x)) (jet r (diffF m) (u x)) e j ≠ 0 →
      ‖((termJet m r (u x) (z x) (w x)).submatrix id e).det‖ ≤
      C * ‖(((termJet m r (u x) (z x) (w x)).submatrix id e).updateCol j (jet r (diffF m) (u x))).det‖ := by
  classical
  apply OracleCoefficientBound.uniform_replacement (fun x => termJet m r (u x) (z x) (w x))
    (fun x => jet r (diffF m) (u x))
  intro x
  obtain ⟨e,he⟩ := he x
  obtain ⟨zc,wc,hzc,hwc,hchart⟩ := chart_eventual_gauge m r hr (u x) (z x) (w x)
    (hz x) (hw x) (hp x) (hq x) e he hb
  have hnear := hu.continuousAt.eventually hchart
  filter_upwards [hnear] with y hy
  obtain ⟨hzi,hwi,hP,hQ,U,hU,hA,hv⟩ := hy
  choose π hπ using fun b => OracleMaximalMinor.root_lists_permute
    ((m b).A+u y • (m b).B).charpoly (Matrix.charpoly_monic _).ne_zero
    (Matrix.charpoly_natDegree_eq_dim _) (fun i => zc b i (u y)) (z y b)
    (hzi b) (hz y b) (hP b) (hp y b)
  choose ρ hρ using fun b => OracleMaximalMinor.root_lists_permute
    ((m b).C+u y • (m b).D).charpoly (Matrix.charpoly_monic _).ne_zero
    (Matrix.charpoly_natDegree_eq_dim _) (fun i => wc b i (u y)) (w y b)
    (hwi b) (hw y b) (hQ b) (hq y b)
  let E := Equiv.sigmaCongrRight (fun b => Equiv.prodCongr (π b) (ρ b))
  refine ⟨U,E,hU,?_,hv⟩
  rw [termJet_permute m r (u y) (fun b i => zc b i (u y)) (fun b i => wc b i (u y)) (z y) (w y) π ρ hπ hρ, hA]
  exact Matrix.submatrix_mul U _ id id E Function.bijective_id

#print axioms actual_uniform_replacement
end
end OracleActualChartGauge
