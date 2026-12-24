module
public import Solution.NeighborhoodGauge
public import Solution.MaximalMinor
public import Solution.CoefficientBound
public import Solution.OrderDetBound
public import Solution.DerivativeEvalBound
public import Solution.FourPencilRegularityModule
public import Solution.ActualRankTransportModule
public import Solution.ActualUniformReplacement
public import Solution.ActualT1
public import Solution.ActualUniformEntries
public import Solution.ActualMinorBound

@[expose] public section

namespace OracleActualChartGauge
open OracleClearedColumns OracleActualMinorPolynomials OracleLocalWronskian
open OracleMaximalMinor OraclePencilRegularity OracleDetBound OraclePolynomialOrder
open Matrix Filter Set
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 0

theorem actual_cutoff_cap {n : Bool → ℕ} (m : ∀ b, PencilPair (n b))
    (hd : RealDiagonalPencils m) (hreal : ∀ b, RealData (m b))
    (N R : ℕ) (hn : ∀ b, n b ≤ N) (hR : Fintype.card (Terms n) ≤ R)
    (hf : diffF m ≠ 0) :
    analyticOrderNatAt (diffF m) 0 ≤ R-1+R*(2*R-1)*(N+N) := by
  classical
  let W := Fintype.card (Terms n)
  have hW : 1 ≤ W := by
    let : Nonempty (Terms n) := ⟨⟨false,0,0⟩⟩
    exact Fintype.card_pos
  have hT := actual_T1_nonzero m hf (actual_eventual_real_minor_roots m hd hreal 1)
  obtain ⟨r,hr0,hrW,hrT,hrmax⟩ := maximal_nonzero (fun k => Tpoly m k 1) W hW hT
  have hrR := hrW.trans hR
  let q := analyticOrderNatAt (diffF m) 0
  by_cases htop : analyticOrderAt (diffF m) 0 = ⊤
  · simp [analyticOrderNatAt,htop]
  have hord : (q : ℕ∞) ≤ analyticOrderAt (diffF m) 0 :=
    le_of_eq (Nat.cast_analyticOrderNatAt htop)
  change q ≤ _
  by_cases hqr : r ≤ q+1
  swap
  · omega
  have hRank (u : ℂ) (z w : ∀ b, Fin (n b+1) → ℂ)
      (hz : ∀ b, Function.Injective (z b)) (hw : ∀ b, Function.Injective (w b))
      (hp : ∀ b i, ((m b).A+u • (m b).B).charpoly.IsRoot (z b i))
      (hq : ∀ b i, ((m b).C+u • (m b).D).charpoly.IsRoot (w b i))
      (e : Fin (r+1) → Terms n) : (numericMatrix m u z w e).det = 0 := by
    by_cases h : r < W
    · exact actual_rank_transport m (r+1) (hrmax h)
        (actual_eventual_real_minor_roots m hd hreal (r+1)) u z w hz hw hp hq e
    · exact actual_rank_card_zero m (r+1) (by omega) u z w e
  have hnear := (polynomial_punctured_nonzero (allDisc m) (allDisc_nonzero m hd)).and
    ((polynomial_punctured_nonzero (Tpoly m r 1) hrT).and
     (analytic_punctured_nonzero (diffF m) (diffF_analytic m) hf))
  obtain ⟨η,hη,hηp⟩ := punctured_real_interval _ hnear
  let X := Set.Ioo (0:ℝ) η
  let : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  let : Nonempty X := ⟨⟨η/2,by constructor <;> linarith⟩⟩
  let u : X → ℂ := fun x => (x.val : ℂ)
  have hu : Continuous u := Complex.continuous_ofReal.comp continuous_subtype_val
  have hregular (x : X) := allDisc_regular m (u x) (hηp x.val x.prop.1 x.prop.2).1
  choose z w hz hw hp hq hzd hwd using hregular
  have hnonzero (x : X) : ∃ e : Fin r → Terms n, (numericMatrix m (u x) (z x) (w x) e).det ≠ 0 := by
    by_contra! hh
    have ht := (hηp x.val x.prop.1 x.prop.2).2.1
    apply ht
    rw [Tpoly_eval m (u x) (z x) (w x) (hz x) (hw x) (hp x) (hq x) r 1]
    exact Finset.sum_eq_zero fun e _ => by rw [hh e]; norm_num
  obtain ⟨C,hC,hreplace⟩ := actual_uniform_replacement m r (by omega) u hu z w hz hw hp hq hnonzero hRank
  obtain ⟨B,S,hB,hS,hentry⟩ := actual_uniform_entries m r
  obtain ⟨D,hD,hderiv⟩ := OracleDerivativeRay.uniform_derivative_ray (diffF m)
    (diffF_analytic m 0 (mem_univ _)) q r hqr hord
  let K : ℝ := C * ((Fintype.card (Equiv.Perm (Fin r)) : ℝ) * (S * D * B^(r-1)))
  have hK : 0 ≤ K := by unfold K; positivity
  refine cutoff_degree_bound (Tpoly m r 1) hrT r R (N+N) q hr0 hrR ?_ 
    ((Fintype.card (Fin r → Terms n) : ℝ) * K^2) ?_
  · have h := Tpoly_degree m N r 1 hn
    simpa [Nat.mul_assoc] using h
  have h0 : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hlt : ∀ᶠ x : ℝ in 𝓝[>] 0, x < η := (eventually_lt_nhds hη).filter_mono nhdsWithin_le_nhds
  have h1 : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 := (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [h0,hlt,h1,hderiv] with x hx hxe hx1 hdx
  let a : X := ⟨x,hx,hxe⟩
  have hux : u a = (x : ℂ) := rfl
  have hunorm : ‖u a‖ ≤ 1 := by rw [hux,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]; exact hx1.le
  have hh := hentry (u a) hunorm (z a) (w a) (hp a) (hq a)
  have hfx : diffF m (u a) ≠ 0 := (hηp x hx hxe).2.2
  have hd0 : 0 ≤ D * x^(q+1-r) := mul_nonneg hD (pow_nonneg hx.le _)
  have hray (e : Fin r → Terms n) :
      ‖(numericMatrix m (u a) (z a) (w a) e).det‖ ≤ K * x^(q+1-r) := by
    have h := actual_minor_bound m r (by omega) (u a) (z a) (w a)
      (full_den m (u a) (z a) (w a) (hz a) (hw a) (hp a) (hq a)) hfx
      C B S (D*x^(q+1-r)) hC hB hS hd0 (hreplace a) hh.1 hh.2
      (by rw [hux]; exact hdx) e
    exact h.trans_eq (by unfold K; ring)
  rw [← hux,Tpoly_eval m (u a) (z a) (w a) (hz a) (hw a) (hp a) (hq a) r 1]
  have hh' := square_sum_bound (fun e : Fin r → Terms n => (numericMatrix m (u a) (z a) (w a) e).det)
    (K*x^(q+1-r)) (mul_nonneg hK (pow_nonneg hx.le _)) hray
  simpa only [Nat.mul_one,mul_pow,← pow_mul, mul_comm (q+1-r) 2,mul_assoc] using hh'

#print axioms actual_cutoff_cap
end
end OracleActualChartGauge
