module
public import Solution.ActualMinorPoly
public import Solution.MaximalMinor
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic

@[expose] public section


namespace OracleMinorRank
open Polynomial
open scoped BigOperators
variable {ι : Type*} [Fintype ι]
theorem power_sums_separate (z : ι → ℂ)
    (h : ∀ n : ℕ, ∑ i, (z i)^(n+1) = 0) : ∀ i, z i = 0 := by
  classical
  have hp : ∀ p : ℂ[X], ∑ i, z i * p.eval (z i) = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp_rw [Polynomial.eval_add,mul_add,Finset.sum_add_distrib]
      rw [hp,hq,zero_add]
    | monomial n c =>
      simp_rw [Polynomial.eval_monomial, mul_left_comm (z _) c,← pow_succ']
      rw [← Finset.mul_sum,h n,mul_zero]
  intro j
  by_contra hne
  let s := Finset.univ.filter (fun i => z i ≠ z j)
  let p : ℂ[X] := ∏ i ∈ s, (X-C (z i))
  have hval (i : ι) (hi : z i ≠ z j) : p.eval (z i) = 0 := by
    unfold p
    rw [Polynomial.eval_prod]
    apply Finset.prod_eq_zero (i := i)
    · simp [s,hi]
    · simp
  have hvalj : p.eval (z j) ≠ 0 := by
    unfold p
    rw [Polynomial.eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hneq : z i ≠ z j := (Finset.mem_filter.mp hi).2
    simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    exact sub_ne_zero.mpr hneq.symm
  have hsum := hp p
  let t := Finset.univ.filter (fun i => z i = z j)
  have ht : j ∈ t := by simp [t]
  have he : (∑ i, z i * p.eval (z i)) = ∑ i ∈ t, z j * p.eval (z j) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i => z i = z j)]
    have h0 : (∑ i ∈ Finset.univ.filter (fun i => ¬ z i = z j), z i * p.eval (z i)) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hval i (Finset.mem_filter.mp hi).2,mul_zero]
    rw [h0,add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  rw [he,Finset.sum_const,nsmul_eq_mul] at hsum
  have hcard : (t.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr ⟨j,ht⟩)
  exact (mul_ne_zero hcard (mul_ne_zero hne hvalj)) hsum


end OracleMinorRank

namespace OracleActualMinorPolynomials
open OracleMaximalMinor OracleMinorRank OracleClearedColumns
open Filter Polynomial
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0

theorem actual_rank_transport {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) (r : ℕ)
    (hzero : Tpoly m r 1 = 0)
    (hLarge : ∀ᶠ x : ℝ in atTop,
      ∃ z w : ∀ b, Fin (n b + 1) → ℂ,
        (∀ b, Function.Injective (z b)) ∧ (∀ b, Function.Injective (w b)) ∧
        (∀ b i, ((m b).A + (x:ℂ) • (m b).B).charpoly.IsRoot (z b i)) ∧
        (∀ b i, ((m b).C + (x:ℂ) • (m b).D).charpoly.IsRoot (w b i)) ∧
        (∀ e : Fin r → Terms n, ((numericMatrix m (x:ℂ) z w e).det).im = 0))
    (u : ℂ) (z w : ∀ b, Fin (n b+1) → ℂ)
    (hz : ∀ b, Function.Injective (z b)) (hw : ∀ b, Function.Injective (w b))
    (h1 : ∀ b i, ((m b).A+u • (m b).B).charpoly.IsRoot (z b i))
    (h2 : ∀ b i, ((m b).C+u • (m b).D).charpoly.IsRoot (w b i)) :
    ∀ e : Fin r → Terms n, (numericMatrix m u z w e).det = 0 := by
  have hp (v : ℕ) : Tpoly m r (v+1) = 0 := by
    apply complex_polynomial_zero_atTop
    filter_upwards [hLarge] with x hx
    obtain ⟨zx,wx,hzx,hwx,h1x,h2x,hreal⟩ := hx
    have he := Tpoly_eval m (x:ℂ) zx wx hzx hwx h1x h2x r 1
    rw [hzero,Polynomial.eval_zero] at he
    have hsq : ∑ e : Fin r → Terms n, (numericMatrix m (x:ℂ) zx wx e).det ^ 2 = 0 := by
      simpa using he.symm
    have hdet := complex_real_sum_sq_zero (fun e : Fin r → Terms n => (numericMatrix m (x:ℂ) zx wx e).det) hreal hsq
    rw [Tpoly_eval m (x:ℂ) zx wx hzx hwx h1x h2x r (v+1)]
    apply Finset.sum_eq_zero
    intro e he
    rw [hdet e]
    exact zero_pow (by omega)
  have hs : ∀ v : ℕ, ∑ e : Fin r → Terms n, ((numericMatrix m u z w e).det ^ 2) ^ (v+1) = 0 := by
    intro v
    have he := Tpoly_eval m u z w hz hw h1 h2 r (v+1)
    rw [hp v,Polynomial.eval_zero] at he
    simpa only [← pow_mul] using he.symm
  intro e
  by_contra hn
  exact (pow_ne_zero 2 hn) (power_sums_separate (fun e : Fin r → Terms n => (numericMatrix m u z w e).det ^ 2) hs e)

#print axioms actual_rank_transport
end
end OracleActualMinorPolynomials
