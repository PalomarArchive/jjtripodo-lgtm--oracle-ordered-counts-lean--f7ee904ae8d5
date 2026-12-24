module
public import Solution.ChartLocalGauge
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

namespace OracleActualChartGauge
open OracleClearedColumns OracleActualMinorPolynomials OracleLocalWronskian
open Matrix Filter Set
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 600000

theorem full_den {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) (u : ℂ)
    (z w : ∀ b, Fin (n b+1) → ℂ)
    (hz : ∀ b, Function.Injective (z b)) (hw : ∀ b, Function.Injective (w b))
    (hp : ∀ b i, ((m b).A+u • (m b).B).charpoly.IsRoot (z b i))
    (hq : ∀ b i, ((m b).C+u • (m b).D).charpoly.IsRoot (w b i)) :
    allDen m u z w := by
  intro t
  unfold L P Q
  rw [OraclePairPolynomial.pairDen_eval]
  exact mul_ne_zero (OracleRootBranch.full_root_simple _ _ (hz t.1) (hp t.1) t.2.1)
    (OracleRootBranch.full_root_simple _ _ (hw t.1) (hq t.1) t.2.2)

theorem numeric_continuous {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) {r : ℕ}
    (z w : ∀ b, Fin (n b+1) → ℂ → ℂ) (e : Fin r → Terms n) (x : ℂ)
    (hz : ∀ b i, ContinuousAt (z b i) x) (hw : ∀ b i, ContinuousAt (w b i) x) :
    ContinuousAt (fun u => (numericMatrix m u (fun b i => z b i u) (fun b i => w b i u) e).det) x := by
  apply (continuous_id.matrix_det.continuousAt.comp _)
  apply continuousAt_pi.mpr
  intro k
  apply continuousAt_pi.mpr
  intro j
  apply (MvPolynomial.continuous_eval _).continuousAt.comp
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact continuousAt_id
  · exact hz _ _
  · exact hw _ _

theorem termJet_permute {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) (r : ℕ) (u : ℂ)
    (z w z' w' : ∀ b, Fin (n b+1) → ℂ)
    (π ρ : ∀ b, Fin (n b+1) ≃ Fin (n b+1))
    (hz : ∀ b i, z b (π b i) = z' b i) (hw : ∀ b i, w b (ρ b i) = w' b i) :
    termJet m r u z' w' = (termJet m r u z w).submatrix id
      (Equiv.sigmaCongrRight (fun b => Equiv.prodCongr (π b) (ρ b))) := by
  ext k t
  change jetValue (m t.1) k.val u (z' t.1 t.2.1) (w' t.1 t.2.2) =
    jetValue (m t.1) k.val u (z t.1 (π t.1 t.2.1)) (w t.1 (ρ t.1 t.2.2))
  rw [hz,hw]

theorem chart_eventual_gauge {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) (r : ℕ)
    (hr : 0 < r) (x : ℂ)
    (zx wx : ∀ b, Fin (n b+1) → ℂ)
    (hzx : ∀ b, Function.Injective (zx b)) (hwx : ∀ b, Function.Injective (wx b))
    (hPx : ∀ b i, ((m b).A+x • (m b).B).charpoly.IsRoot (zx b i))
    (hQx : ∀ b i, ((m b).C+x • (m b).D).charpoly.IsRoot (wx b i))
    (e : Fin r → Terms n) (he : (numericMatrix m x zx wx e).det ≠ 0)
    (hb : ∀ u : ℂ, ∀ z w : ∀ b, Fin (n b+1) → ℂ,
      (∀ b, Function.Injective (z b)) → (∀ b, Function.Injective (w b)) →
      (∀ b i, ((m b).A+u • (m b).B).charpoly.IsRoot (z b i)) →
      (∀ b i, ((m b).C+u • (m b).D).charpoly.IsRoot (w b i)) →
      ∀ E : Fin (r+1) → Terms n, (numericMatrix m u z w E).det = 0) :
    ∃ z w : ∀ b, Fin (n b+1) → ℂ → ℂ,
      (∀ b i, z b i x = zx b i) ∧ (∀ b i, w b i x = wx b i) ∧
      ∀ᶠ y in 𝓝 x,
       (∀ b, Function.Injective (fun i => z b i y)) ∧
       (∀ b, Function.Injective (fun i => w b i y)) ∧
       (∀ b i, ((m b).A+y • (m b).B).charpoly.IsRoot (z b i y)) ∧
       (∀ b i, ((m b).C+y • (m b).D).charpoly.IsRoot (w b i y)) ∧
       ∃ U : Matrix (Fin r) (Fin r) ℂ, U.det ≠ 0 ∧
       termJet m r y (fun b i => z b i y) (fun b i => w b i y) =
          U * termJet m r x zx wx ∧ jet r (diffF m) y = U *ᵥ jet r (diffF m) x := by
  choose z hz0 hz using fun b => OracleRootBranch.root_chart (m b).A (m b).B x (zx b) (hzx b) (hPx b)
  choose w hw0 hw using fun b => OracleRootBranch.root_chart (m b).C (m b).D x (wx b) (hwx b) (hQx b)
  have hz' := Filter.eventually_all.mpr hz
  have hw' := Filter.eventually_all.mpr hw
  have hcx : ContinuousAt (fun u => (numericMatrix m u (fun b i => z b i u) (fun b i => w b i u) e).det) x :=
    numeric_continuous m z w e x (fun b i => ((hz b).self_of_nhds.1 i).continuousAt)
      (fun b i => ((hw b).self_of_nhds.1 i).continuousAt)
  have hdet : (numericMatrix m x (fun b i => z b i x) (fun b i => w b i x) e).det ≠ 0 := by
    simp_rw [hz0,hw0]
    exact he
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp (hz'.and (hw'.and (hcx.eventually_ne hdet)))
  let s := Metric.ball x δ
  have hx : x ∈ s := Metric.mem_ball_self hδ
  have H (u : ℂ) (hu : u ∈ s) := hball (show dist u x < δ from hu)
  refine ⟨z,w,hz0,hw0,?_⟩
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  have hyz := (H y hy).1
  have hyw := (H y hy).2.1
  refine ⟨fun b => (hyz b).2.1,fun b => (hyw b).2.1,fun b => (hyz b).2.2.1,
    fun b => (hyw b).2.2.1,?_⟩
  obtain ⟨U,hU,hg,hv⟩ := actual_chart_local_gauge m r hr z w s Metric.isOpen_ball
    (convex_ball x δ).isPreconnected (fun u hu b => ((H u hu).1 b).1)
    (fun u hu b => ((H u hu).2.1 b).1) (fun u hu b => ((H u hu).1 b).2.1)
    (fun u hu b => ((H u hu).2.1 b).2.1) (fun u hu b => ((H u hu).1 b).2.2.1)
    (fun u hu b => ((H u hu).2.1 b).2.2.1)
    (fun u hu => full_den m u _ _ (fun b => ((H u hu).1 b).2.1)
       (fun b => ((H u hu).2.1 b).2.1) (fun b => ((H u hu).1 b).2.2.1)
       (fun b => ((H u hu).2.1 b).2.2.1)) e (fun u hu => (H u hu).2.2)
    (fun u hu => hb u _ _ (fun b => ((H u hu).1 b).2.1)
      (fun b => ((H u hu).2.1 b).2.1) (fun b => ((H u hu).1 b).2.2.1)
      (fun b => ((H u hu).2.1 b).2.2.1)) x y hx hy
  simp_rw [hz0,hw0] at hg
  exact ⟨U,hU,hg,hv⟩

#print axioms full_den
#print axioms numeric_continuous
#print axioms termJet_permute
#print axioms chart_eventual_gauge
end
end OracleActualChartGauge
