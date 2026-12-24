module
public import Solution.ActualChartGauge
public import Solution.WeightedGauge

@[expose] public section

namespace OracleActualChartGauge
open OracleClearedColumns OracleActualMinorPolynomials OracleLocalWronskian
open Matrix Filter Set
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 500000

theorem chart_extension_eq {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) (r : ℕ)
    (z w : ∀ b, Fin (n b+1) → ℂ → ℂ) (s : Set ℂ) (hs : IsOpen s)
    (hz : ∀ u ∈ s, ∀ b i, DifferentiableAt ℂ (z b i) u)
    (hw : ∀ u ∈ s, ∀ b i, DifferentiableAt ℂ (w b i) u)
    (hP : ∀ u ∈ s, ∀ b i, ((m b).A+u • (m b).B).charpoly.IsRoot (z b i u))
    (hQ : ∀ u ∈ s, ∀ b i, ((m b).C+u • (m b).D).charpoly.IsRoot (w b i u))
    (hL : ∀ u ∈ s, allDen m u (fun b i => z b i u) (fun b i => w b i u))
    (u : ℂ) (hu : u ∈ s) (e : Fin r → Terms n) (t : Terms n) :
    extendBlock r (termF m z w) e (termF m z w t) u =
      ((termJet m (r+1) u (fun b i => z b i u) (fun b i => w b i u)).submatrix
      (finSumFinEquiv : Fin r ⊕ Fin 1 ≃ Fin (r+1))
      (Sum.elim e (fun _ : Fin 1 => t))) := by
  rw [← chart_jet_eq m (r+1) z w s hs hz hw hP hQ hL u hu]
  ext i j
  cases i <;> cases j <;> simp [extendBlock,jetBasis,jetMatrix,jet,Matrix.submatrix,Fin.val_eq_zero]

theorem actual_chart_local_gauge {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) (r : ℕ)
    (hr : 0 < r) (z w : ∀ b, Fin (n b+1) → ℂ → ℂ) (s : Set ℂ) (hs : IsOpen s) (hc : IsPreconnected s)
    (hz : ∀ u ∈ s, ∀ b i, AnalyticAt ℂ (z b i) u)
    (hw : ∀ u ∈ s, ∀ b i, AnalyticAt ℂ (w b i) u)
    (hzi : ∀ u ∈ s, ∀ b, Function.Injective (fun i => z b i u))
    (hwi : ∀ u ∈ s, ∀ b, Function.Injective (fun i => w b i u))
    (hP : ∀ u ∈ s, ∀ b i, ((m b).A+u • (m b).B).charpoly.IsRoot (z b i u))
    (hQ : ∀ u ∈ s, ∀ b i, ((m b).C+u • (m b).D).charpoly.IsRoot (w b i u))
    (hL : ∀ u ∈ s, allDen m u (fun b i => z b i u) (fun b i => w b i u))
    (e : Fin r → Terms n)
    (hd : ∀ u ∈ s, (numericMatrix m u (fun b i => z b i u) (fun b i => w b i u) e).det ≠ 0)
    (hb : ∀ u ∈ s, ∀ E : Fin (r+1) → Terms n,
        (numericMatrix m u (fun b i => z b i u) (fun b i => w b i u) E).det = 0)
    (x y : ℂ) (hx : x ∈ s) (hy : y ∈ s) :
    ∃ U : Matrix (Fin r) (Fin r) ℂ, U.det ≠ 0 ∧
      termJet m r y (fun b i => z b i y) (fun b i => w b i y) =
        U * termJet m r x (fun b i => z b i x) (fun b i => w b i x) ∧
      jet r (diffF m) y = U *ᵥ jet r (diffF m) x := by
  let F := termF m z w
  have hFa (u : ℂ) (hu : u ∈ s) (t : Terms n) : AnalyticAt ℂ (F t) u :=
    F_analytic (m t.1) (z t.1 t.2.1) (w t.1 t.2.2) u (hz u hu _ _) (hw u hu _ _) (hL u hu t)
  have hf : Set.EqOn (diffF m) (fun u => ∑ t : Terms n, weight t * F t u) s :=
    fun u hu => diffF_sum m (fun b i => z b i u) (fun b i => w b i u) u (hzi u hu) (hwi u hu) (hP u hu) (hQ u hu)
  have hjet (u : ℂ) (hu : u ∈ s) :
      jetMatrix r F u = termJet m r u (fun b i => z b i u) (fun b i => w b i u) :=
    chart_jet_eq m r z w s hs (fun u hu b i => (hz u hu b i).differentiableAt)
      (fun u hu b i => (hw u hu b i).differentiableAt) hP hQ hL u hu
  have hbasis (u : ℂ) (hu : u ∈ s) : (jetBasis r F e u).det ≠ 0 := by
    unfold jetBasis
    rw [hjet u hu]
    exact fun h => hd u hu ((numeric_det_zero_iff m r u _ _ (hL u hu) e).mpr h)
  have hblock (u : ℂ) (hu : u ∈ s) (t : Terms n) : (extendBlock r F e (F t) u).det = 0 := by
    change (extendBlock r (termF m z w) e (termF m z w t) u).det = 0
    rw [chart_extension_eq m r z w s hs (fun u hu b i => (hz u hu b i).differentiableAt)
      (fun u hu b i => (hw u hu b i).differentiableAt) hP hQ hL u hu e t]
    exact numeric_extension_zero m r _ _ u (hL u hu) (hb u hu) e t
  obtain ⟨U,hU,hg,hv⟩ := local_jet_weighted_gauge r F e (diffF m) weight s hs hc hr hFa hf hbasis hblock x y hx hy
  rw [hjet x hx,hjet y hy] at hg
  exact ⟨U,hU,hg,hv⟩

#print axioms chart_extension_eq
#print axioms actual_chart_local_gauge
end
end OracleActualChartGauge
