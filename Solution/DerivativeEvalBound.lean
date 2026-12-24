module
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Asymptotics.Basic
public import Mathlib.Topology.Order.OrderClosed
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Linarith

@[expose] public section

open scoped Topology BigOperators
open Filter

namespace OracleDerivativeRay
noncomputable section

theorem derivative_bound_one (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
    (m k n : ℕ) (hkn : k+n ≤ m)
    (hord : (m : ℕ∞) ≤ analyticOrderAt f 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in 𝓝[>] 0,
      ‖iteratedDeriv k f (x : ℂ)‖ ≤ C * x ^ n := by
  have hf' : AnalyticAt ℂ (iteratedDeriv k f) 0 := by
    rw [iteratedDeriv_eq_iterate]
    exact hf.iterated_deriv k
  have hz := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mp hord
  have hvan : ∀ i < n, iteratedDeriv i (iteratedDeriv k f) 0 = 0 := by
    intro i hi
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
      ← iteratedDeriv_eq_iterate]
    exact hz (i+k) (by omega)
  obtain ⟨g,hg,heq⟩ := (natCast_le_analyticOrderAt hf').mp
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf').mpr hvan)
  have hlim : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hgb : ∀ᶠ z in 𝓝 (0:ℂ), ‖g z‖ < ‖g 0‖+1 :=
    hg.continuousAt.norm.tendsto (gt_mem_nhds (lt_add_of_pos_right _ zero_lt_one))
  have hx : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  refine ⟨‖g 0‖+1, by positivity,?_⟩
  filter_upwards [hlim.eventually heq,hlim.eventually hgb,hx] with x he hbound hx'
  rw [he,sub_zero,smul_eq_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx',mul_comm]
  exact mul_le_mul_of_nonneg_right hbound.le (pow_nonneg hx'.le _)

theorem uniform_derivative_ray (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
    (m r : ℕ) (hr : r ≤ m+1)
    (hord : (m : ℕ∞) ≤ analyticOrderAt f 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ k : Fin r,
      ‖iteratedDeriv k.val f (x : ℂ)‖ ≤ C * x ^ (m+1-r) := by
  classical
  have h (k : Fin r) := derivative_bound_one f hf m k.val (m+1-r)
     (by have hk := k.isLt; omega) hord
  choose C hC hb using h
  let K := ∑ k : Fin r, C k
  have hK : 0 ≤ K := Finset.sum_nonneg (fun k _ => hC k)
  refine ⟨K,hK,?_⟩
  have hall : ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ k, ‖iteratedDeriv k.val f (x : ℂ)‖ ≤ C k * x^(m+1-r) :=
    Filter.eventually_all.mpr hb
  have hx : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  filter_upwards [hall,hx] with x hxb hx'
  intro k
  have hk : C k ≤ K := Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ k)
  exact (hxb k).trans (mul_le_mul_of_nonneg_right hk (pow_nonneg hx'.le _))

end
end OracleDerivativeRay

#print axioms OracleDerivativeRay.derivative_bound_one
#print axioms OracleDerivativeRay.uniform_derivative_ray


open scoped BigOperators
open Set
namespace OracleBoundedEval
noncomputable section

theorem mv_eval_bounded {σ : Type*} (p : MvPolynomial σ ℂ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : σ → ℂ, (∀ j, ‖v j‖ ≤ R) →
      ‖MvPolynomial.eval v p‖ ≤ C := by
  let S : Set (σ → ℂ) := Set.pi univ (fun _ => Metric.closedBall (0 : ℂ) R)
  have hS : IsCompact S := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  have hc : Continuous (fun v : σ → ℂ => ‖MvPolynomial.eval v p‖) :=
    (MvPolynomial.continuous_eval p).norm
  obtain ⟨C,hC⟩ := (hS.image hc).bddAbove
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro v hv
  have hvS : v ∈ S := by
    intro j hj
    simpa [Metric.mem_closedBall, dist_zero_right] using hv j
  exact (hC ⟨v,hvS,rfl⟩).trans (le_max_left _ _)

theorem mv_eval_family_bounded {ι σ : Type*} [Fintype ι]
    (p : ι → MvPolynomial σ ℂ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (v : σ → ℂ), (∀ j, ‖v j‖ ≤ R) →
      ‖MvPolynomial.eval v (p i)‖ ≤ C := by
  classical
  choose C hC hb using (fun i => mv_eval_bounded (p i) R)
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC i,?_⟩
  intro i v hv
  exact (hb i v hv).trans (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i))

theorem exp_neg_norm_bound (z : ℂ) (B : ℝ) (h : ‖z‖ ≤ B) :
    ‖Complex.exp (-z)‖ ≤ Real.exp B := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hh := Complex.re_le_norm (-z)
  exact hh.trans (by simpa only [norm_neg] using h)

theorem scaled_exp_norm_bound (L E : ℂ) (s : ℕ) (BL BE : ℝ)
    (hL : ‖L‖ ≤ BL) (hE : ‖E‖ ≤ BE) :
    ‖L ^ s * Complex.exp (-E)‖ ≤ BL ^ s * Real.exp BE := by
  rw [norm_mul,norm_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hL _) (exp_neg_norm_bound E BE hE)
    (norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans hL) _)

end
end OracleBoundedEval
#print axioms OracleBoundedEval.mv_eval_bounded
#print axioms OracleBoundedEval.mv_eval_family_bounded
#print axioms OracleBoundedEval.exp_neg_norm_bound
#print axioms OracleBoundedEval.scaled_exp_norm_bound
