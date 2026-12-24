module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Tactic.Linarith
public import Lean.Elab.Tactic.Omega

@[expose] public section

open scoped Topology
open Filter Polynomial

namespace OraclePolynomialOrder
noncomputable section

theorem degree_of_positive_ray_bound (P : ℂ[X]) (hP : P ≠ 0) (n : ℕ) (C : ℝ)
    (hb : ∀ᶠ x : ℝ in 𝓝[>] 0, ‖P.eval (x : ℂ)‖ ≤ C * x ^ n) :
    n ≤ P.natDegree := by
  rcases P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP 0 with ⟨Q,hQ,hnot⟩
  let k := P.rootMultiplicity 0
  have hfac : P = X ^ k * Q := by simpa [k] using hQ
  have hQ0 : Q.eval 0 ≠ 0 := by
    intro h
    exact hnot (Polynomial.dvd_iff_isRoot.mpr h)
  have hQne : Q ≠ 0 := fun hh => hQ0 (by simp [hh])
  have hkd : k ≤ P.natDegree := by
    rw [hfac, natDegree_mul (pow_ne_zero _ X_ne_zero) hQne, natDegree_X_pow]
    omega
  by_contra! hn
  have hkn : k < n := lt_of_le_of_lt hkd hn
  let l := 𝓝[>] (0 : ℝ)
  have hne : NeBot l := nhdsGT_neBot 0
  have hx : ∀ᶠ x : ℝ in l, 0 < x := self_mem_nhdsWithin
  have hle : ∀ᶠ x : ℝ in l, ‖Q.eval (x : ℂ)‖ ≤ C * x ^ (n-k) := by
    filter_upwards [hx,hb] with x hx' hbx
    rw [hfac, eval_mul, eval_pow, eval_X,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hx'] at hbx
    have hrw : C * x ^ n = x ^ k * (C * x ^ (n-k)) := by
      rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hkn.le]
    rw [hrw] at hbx
    exact le_of_mul_le_mul_left hbx (pow_pos hx' _)
  have htQ : Tendsto (fun x : ℝ => ‖Q.eval (x : ℂ)‖) l (𝓝 ‖Q.eval 0‖) := by
    have hc : Continuous (fun x : ℝ => ‖Q.eval (x : ℂ)‖) :=
      (Q.continuous.comp Complex.continuous_ofReal).norm
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htC : Tendsto (fun x : ℝ => C * x ^ (n-k)) l (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => C * x ^ (n-k)) := continuous_const.mul (continuous_id.pow _)
    have hh := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds : l ≤ 𝓝 (0 : ℝ))
    simpa [zero_pow (by omega : n-k ≠ 0)] using hh
  have hzero : ‖Q.eval 0‖ ≤ 0 := le_of_tendsto_of_tendsto htQ htC hle
  exact hQ0 (norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _)))

theorem cutoff_degree_bound (P : ℂ[X]) (hP : P ≠ 0) (r R h m : ℕ)
    (hr0 : 1 ≤ r) (hr : r ≤ R)
    (hd : P.natDegree ≤ 2*r*(2*r-1)*h)
    (C : ℝ)
    (hb : ∀ᶠ x : ℝ in 𝓝[>] 0, ‖P.eval (x : ℂ)‖ ≤ C * x ^ (2*(m+1-r))) :
    m ≤ R-1+R*(2*R-1)*h := by
  have hb' := degree_of_positive_ray_bound P hP _ C hb
  have hD : r*(2*r-1)*h ≤ R*(2*R-1)*h :=
    Nat.mul_le_mul_right h (Nat.mul_le_mul hr (by omega))
  have hrd : 2*(m+1-r) ≤ 2*(r*(2*r-1)*h) := by
    simpa only [Nat.mul_assoc] using hb'.trans hd
  omega

end
end OraclePolynomialOrder

#print axioms OraclePolynomialOrder.degree_of_positive_ray_bound
#print axioms OraclePolynomialOrder.cutoff_degree_bound


open scoped BigOperators
open Matrix Finset
namespace OracleDetBound
noncomputable section
variable {r : Type*} [Fintype r] [DecidableEq r]

def scaleCols (s : r → ℂ) (A : Matrix r r ℂ) : Matrix r r ℂ :=
  A * Matrix.diagonal s

theorem det_scaleCols (s : r → ℂ) (A : Matrix r r ℂ) :
    (scaleCols s A).det = A.det * ∏ i, s i := by
  rw [scaleCols,Matrix.det_mul,Matrix.det_diagonal]

theorem scaleCols_update (s : r → ℂ) (A : Matrix r r ℂ) (j : r) (v : r → ℂ) :
    scaleCols s (A.updateCol j v) = (scaleCols s A).updateCol j (s j • v) := by
  ext i k
  by_cases h : k=j
  · subst k
    simp [scaleCols, Matrix.mul_diagonal, mul_comm]
  · simp [scaleCols, Matrix.mul_diagonal, h]

theorem scaled_replacement_bound (s : r → ℂ) (A : Matrix r r ℂ) (j : r) (v : r → ℂ)
    (C : ℝ) (h : ‖A.det‖ ≤ C * ‖(A.updateCol j v).det‖) :
    ‖(scaleCols s A).det‖ ≤ C * ‖((scaleCols s A).updateCol j (s j • v)).det‖ := by
  rw [← scaleCols_update,det_scaleCols,det_scaleCols,norm_mul,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

theorem norm_det_one_col_le (A : Matrix r r ℂ) (j : r) (S B : ℝ)
    (hS0 : 0 ≤ S) (_hB0 : 0 ≤ B)
    (hS : ∀ i, ‖A i j‖ ≤ S)
    (hB : ∀ i k, k ≠ j → ‖A i k‖ ≤ B) :
    ‖A.det‖ ≤ (Fintype.card (Equiv.Perm r) : ℝ) * (S * B ^ (Fintype.card r-1)) := by
  classical
  rw [Matrix.det_apply]
  calc
    ‖∑ σ : Equiv.Perm r, Equiv.Perm.sign σ • ∏ i, A (σ i) i‖
        ≤ ∑ σ : Equiv.Perm r, ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm r, S * B ^ (Fintype.card r-1) := by
      apply Finset.sum_le_sum
      intro σ hσ
      have hs : ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ = ‖∏ i, A (σ i) i‖ := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hs,norm_prod,← Finset.mul_prod_erase Finset.univ
        (fun i => ‖A (σ i) i‖) (Finset.mem_univ j)]
      refine mul_le_mul (hS _) ?_ (by positivity) hS0
      calc
        ∏ i ∈ Finset.univ.erase j, ‖A (σ i) i‖ ≤ ∏ _i ∈ Finset.univ.erase j, B :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i hi => hB _ _ (Finset.mem_erase.mp hi).1)
        _ = B ^ (Fintype.card r-1) := by simp
    _ = _ := by simp [nsmul_eq_mul]

theorem scaled_replacement_one_col_bound (s : r → ℂ) (A : Matrix r r ℂ) (j : r)
    (v : r → ℂ) (C S B : ℝ) (hC : 0 ≤ C) (hS0 : 0 ≤ S) (hB0 : 0 ≤ B)
    (h : ‖A.det‖ ≤ C * ‖(A.updateCol j v).det‖)
    (hS : ∀ i, ‖s j * v i‖ ≤ S)
    (hB : ∀ i k, k ≠ j → ‖(scaleCols s A) i k‖ ≤ B) :
    ‖(scaleCols s A).det‖ ≤ C * ((Fintype.card (Equiv.Perm r) : ℝ) * (S * B ^ (Fintype.card r-1))) := by
  apply (scaled_replacement_bound s A j v C h).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply norm_det_one_col_le _ j S B hS0 hB0
  · intro i
    rw [Matrix.updateCol_self]
    simpa only [Pi.smul_apply,smul_eq_mul] using hS i
  · intro i k hk
    rw [Matrix.updateCol_ne hk]
    exact hB i k hk

theorem square_sum_bound {ι : Type*} [Fintype ι] (a : ι → ℂ) (K : ℝ)
    (_hK : 0 ≤ K) (h : ∀ i, ‖a i‖ ≤ K) :
    ‖∑ i, (a i)^2‖ ≤ (Fintype.card ι : ℝ) * K^2 := by
  calc
    ‖∑ i, (a i)^2‖ ≤ ∑ i, ‖(a i)^2‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, K^2 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h i) _
    _ = _ := by simp [nsmul_eq_mul]

end
end OracleDetBound

#print axioms OracleDetBound.scaled_replacement_bound
#print axioms OracleDetBound.norm_det_one_col_le
#print axioms OracleDetBound.scaled_replacement_one_col_bound
#print axioms OracleDetBound.square_sum_bound
