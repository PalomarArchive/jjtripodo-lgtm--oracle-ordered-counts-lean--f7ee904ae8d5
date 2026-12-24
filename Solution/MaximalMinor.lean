module
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Linarith
public import Lean.Elab.Tactic.Omega

@[expose] public section

open scoped Topology BigOperators
open Filter Set Polynomial Matrix

namespace OracleMaximalMinor
noncomputable section

theorem maximal_nonzero (T : ℕ → ℂ[X]) (R : ℕ) (hR : 1 ≤ R) (hT : T 1 ≠ 0) :
    ∃ r, 1 ≤ r ∧ r ≤ R ∧ T r ≠ 0 ∧ (r < R → T (r+1) = 0) := by
  classical
  let r := Nat.findGreatest (fun k => T k ≠ 0) R
  have h1 : 1 ≤ r := Nat.le_findGreatest hR hT
  have h2 : r ≤ R := Nat.findGreatest_le R
  have h3 : T r ≠ 0 := Nat.findGreatest_spec (P := fun k => T k ≠ 0) hR hT
  refine ⟨r,h1,h2,h3,?_⟩
  intro hr
  by_contra hn
  have h4 : r+1 ≤ r := Nat.le_findGreatest (by omega : r+1 ≤ R) hn
  omega

theorem real_large_nonzero (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f univ)
    (hn : f ≠ 0) (B : ℝ) : ∃ u : ℝ, B < u ∧ f (u : ℂ) ≠ 0 := by
  by_contra! h
  have hcl : ((B+1 : ℝ) : ℂ) ∈ closure ({z : ℂ | f z = 0} \ {((B+1 : ℝ) : ℂ)}) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    refine ⟨((B+1+ε/2 : ℝ) : ℂ),⟨h _ (by linarith),?_⟩,?_⟩
    · simp only [mem_singleton_iff]
      exact fun he => by
        have he' := congrArg Complex.re he
        simp only [Complex.ofReal_re] at he'
        linarith
    · rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
  apply hn
  funext z
  exact hf.eqOn_zero_of_preconnected_of_mem_closure isPreconnected_univ (mem_univ _) hcl (mem_univ z)

theorem analytic_punctured_nonzero (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f univ)
    (hn : f ≠ 0) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≠ 0 := by
  rcases (hf 0 (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    apply hn
    funext z
    exact hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ 0) h (mem_univ z)
  · exact h

theorem polynomial_punctured_nonzero (P : ℂ[X]) (hP : P ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), P.eval z ≠ 0 := by
  exact (Polynomial.eventually_cofinite_not_isRoot hP).filter_mono (nhdsNE_le_cofinite 0)

theorem punctured_real_interval (p : ℂ → Prop)
    (hp : ∀ᶠ z in 𝓝[≠] (0 : ℂ), p z) :
    ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η → p (u : ℂ) := by
  obtain ⟨η,hη,h⟩ := Metric.mem_nhdsWithin_iff.mp hp
  refine ⟨η,hη,?_⟩
  intro u hu hu'
  apply h
  constructor
  · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
    exact hu'
  · simpa using hu.ne'

theorem no_more_columns {r c : Type*} [Fintype r] [DecidableEq r] [Fintype c]
    (A : Matrix r c ℂ) (e : r → c) (h : Fintype.card c < Fintype.card r) :
    (A.submatrix id e).det = 0 := by
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt e h
  exact Matrix.det_zero_of_column_eq hij (fun k => by simp [Matrix.submatrix,he])

end
end OracleMaximalMinor

#print axioms OracleMaximalMinor.maximal_nonzero
#print axioms OracleMaximalMinor.real_large_nonzero
#print axioms OracleMaximalMinor.analytic_punctured_nonzero
#print axioms OracleMaximalMinor.polynomial_punctured_nonzero
#print axioms OracleMaximalMinor.punctured_real_interval
#print axioms OracleMaximalMinor.no_more_columns

namespace OracleMaximalMinor
open scoped BigOperators
open Filter Set Polynomial
noncomputable section

theorem complex_polynomial_zero_atTop (P : ℂ[X])
    (h : ∀ᶠ x : ℝ in atTop, P.eval (x : ℂ) = 0) : P = 0 := by
  by_contra hn
  have hs : ({z : ℂ | P.IsRoot z}).Finite := Polynomial.finite_setOfPred_isRoot hn
  obtain ⟨B,hB⟩ := (hs.image Complex.re).bddAbove
  obtain ⟨x,hx,hxB⟩ := (h.and (eventually_gt_atTop B)).exists
  have hx' : (x : ℂ) ∈ {z : ℂ | P.IsRoot z} := hx
  have hmem : x ∈ Complex.re '' {z : ℂ | P.IsRoot z} :=
    ⟨(x : ℂ),hx',Complex.ofReal_re x⟩
  exact (not_le_of_gt hxB) (hB hmem)

theorem complex_real_sum_sq_zero {ι : Type*} [Fintype ι] (z : ι → ℂ)
    (hreal : ∀ i, (z i).im = 0) (h : ∑ i, z i ^ 2 = 0) : ∀ i, z i = 0 := by
  have hcast (i : ι) : ((z i).re : ℂ) = z i := by
    apply Complex.ext <;> simp [hreal]
  have hrealSum : ∑ i, (z i).re ^ 2 = 0 := by
    have hh : ((∑ i, (z i).re ^ 2 : ℝ) : ℂ) = 0 := by
      simpa only [Complex.ofReal_sum, Complex.ofReal_pow, hcast] using h
    exact_mod_cast hh
  intro i
  have hi : (z i).re ^ 2 ≤ ∑ j, (z j).re ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ((z j).re)) (Finset.mem_univ i)
  rw [hrealSum] at hi
  have hz : (z i).re = 0 := by nlinarith
  apply Complex.ext <;> simp [hz,hreal]

theorem T1_nonzero_of_weighted_sum {ι : Type*} [Fintype ι]
    (P : ℂ[X]) (u : ℂ) (z w : ι → ℂ)
    (hreal : ∀ i, (z i).im = 0) (heval : P.eval u = ∑ i, z i ^ 2)
    (hn : ∑ i, w i * z i ≠ 0) : P ≠ 0 := by
  intro hp
  rw [hp, Polynomial.eval_zero] at heval
  have hz := complex_real_sum_sq_zero z hreal heval.symm
  exact hn (Finset.sum_eq_zero fun i _ => by simp [hz])

end
end OracleMaximalMinor

#print axioms OracleMaximalMinor.complex_polynomial_zero_atTop
#print axioms OracleMaximalMinor.complex_real_sum_sq_zero
#print axioms OracleMaximalMinor.T1_nonzero_of_weighted_sum

namespace OracleMaximalMinor
open Polynomial
noncomputable section

theorem root_list_exhaustive {ι : Type*} [Fintype ι]
    (P : ℂ[X]) (hP : P ≠ 0) (hdeg : P.natDegree = Fintype.card ι)
    (z : ι → ℂ) (hz : Function.Injective z) (hroot : ∀ i, P.IsRoot (z i))
    (w : ℂ) (hw : P.IsRoot w) : ∃ i, z i = w := by
  classical
  let S := Finset.univ.image z
  have hS : ∀ x ∈ S, P.eval x = 0 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact hroot i
  have hcard : P.natDegree ≤ S.card := by
    rw [hdeg]
    simp [S,Finset.card_image_of_injective _ hz]
  have hR := Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero hS hcard hP
  have hm : w ∈ P.roots := (Polynomial.mem_roots hP).2 hw
  rw [hR] at hm
  have hm' : w ∈ S := hm
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hm'
  exact ⟨i,he⟩

theorem root_lists_permute {ι : Type*} [Fintype ι]
    (P : ℂ[X]) (hP : P ≠ 0) (hdeg : P.natDegree = Fintype.card ι)
    (z w : ι → ℂ) (hz : Function.Injective z) (hw : Function.Injective w)
    (hzroot : ∀ i, P.IsRoot (z i)) (hwroot : ∀ i, P.IsRoot (w i)) :
    ∃ π : ι ≃ ι, ∀ i, z (π i) = w i := by
  classical
  choose e he using (fun i => root_list_exhaustive P hP hdeg z hz hzroot (w i) (hwroot i))
  have hinj : Function.Injective e := fun i j hij => hw (by rw [← he i, ← he j,hij])
  exact ⟨Equiv.ofBijective e ⟨hinj,Finite.surjective_of_injective hinj⟩,he⟩

end
end OracleMaximalMinor

#print axioms OracleMaximalMinor.root_list_exhaustive
#print axioms OracleMaximalMinor.root_lists_permute
