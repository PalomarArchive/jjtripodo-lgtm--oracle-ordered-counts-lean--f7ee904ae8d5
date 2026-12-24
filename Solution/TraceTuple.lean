module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open scoped BigOperators
open Finset
open Polynomial

namespace OracleGramDescent
noncomputable section

variable {b : Type*} [Fintype b] [DecidableEq b]
variable {ι : b → Type*} [∀ j, Fintype (ι j)]

/-- Evaluate the free time variable and one root from each pencil. -/
def rootPoint (u : ℂ) (root : ∀ j, ι j → ℂ) (a : ∀ j, ι j) :
    Option b → ℂ
  | none => u
  | some j => root j (a j)

def monomialDescent (S : b → ℕ → ℂ[X]) (d : Option b →₀ ℕ) (c : ℂ) : ℂ[X] :=
  C c * X ^ d none * ∏ j, S j (d (some j))

def tupleDescent (S : b → ℕ → ℂ[X]) (p : MvPolynomial (Option b) ℂ) : ℂ[X] :=
  ∑ d ∈ p.support, monomialDescent S d (p.coeff d)

theorem monomialDescent_eval (S : b → ℕ → ℂ[X]) (u : ℂ)
    (root : ∀ j, ι j → ℂ)
    (hS : ∀ j m, (S j m).eval u = ∑ i, root j i ^ m)
    (d : Option b →₀ ℕ) (c : ℂ) :
    (monomialDescent S d c).eval u =
      ∑ a : ∀ j, ι j, MvPolynomial.eval (rootPoint u root a)
        (MvPolynomial.monomial d c) := by
  classical
  simp only [monomialDescent, eval_mul, eval_C, eval_pow, eval_X, eval_prod,
    hS, MvPolynomial.eval_monomial]
  simp_rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option,
    rootPoint, ← mul_assoc]
  rw [Fintype.prod_sum]
  rw [Finset.mul_sum]

theorem tupleDescent_eval (S : b → ℕ → ℂ[X]) (u : ℂ)
    (root : ∀ j, ι j → ℂ)
    (hS : ∀ j m, (S j m).eval u = ∑ i, root j i ^ m)
    (p : MvPolynomial (Option b) ℂ) :
    (tupleDescent S p).eval u = ∑ a : ∀ j, ι j, MvPolynomial.eval (rootPoint u root a) p := by
  classical
  unfold tupleDescent
  change (Polynomial.evalRingHom u) (∑ d ∈ p.support, monomialDescent S d (p.coeff d)) = _
  rw [map_sum]
  change (∑ d ∈ p.support, (monomialDescent S d (p.coeff d)).eval u) = _
  simp_rw [monomialDescent_eval S u root hS]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  conv_rhs => rw [p.as_sum]
  simp only [map_sum]

omit [DecidableEq b] in
theorem monomialDescent_degree (S : b → ℕ → ℂ[X])
    (hS : ∀ j m, (S j m).natDegree ≤ m)
    (d : Option b →₀ ℕ) (c : ℂ) :
    (monomialDescent S d c).natDegree ≤ d.sum (fun _ e => e) := by
  classical
  unfold monomialDescent
  calc
    _ ≤ (C c * X ^ d none).natDegree + (∏ j, S j (d (some j))).natDegree :=
      natDegree_mul_le
    _ ≤ ((C c).natDegree + (X ^ d none : ℂ[X]).natDegree) +
        ∑ j, (S j (d (some j))).natDegree :=
      Nat.add_le_add natDegree_mul_le (natDegree_prod_le _ _)
    _ ≤ d none + ∑ j, d (some j) := by
      simp only [natDegree_C, natDegree_X_pow, zero_add]
      exact Nat.add_le_add_left (Finset.sum_le_sum fun j _ => hS j _) _
    _ = d.sum (fun _ e => e) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option]

omit [DecidableEq b] in
theorem tupleDescent_degree (S : b → ℕ → ℂ[X])
    (hS : ∀ j m, (S j m).natDegree ≤ m)
    (p : MvPolynomial (Option b) ℂ) :
    (tupleDescent S p).natDegree ≤ p.totalDegree := by
  classical
  unfold tupleDescent
  apply natDegree_sum_le_of_forall_le
  intro d hd
  exact (monomialDescent_degree S hS d _).trans (MvPolynomial.le_totalDegree hd)

end
end OracleGramDescent


open scoped BigOperators
open Finset Polynomial Matrix

namespace OracleTracePower
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pencil (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ[X] :=
  fun i j => C (A i j) + X * C (B i j)

def tracePower (A B : Matrix ι ι ℂ) (m : ℕ) : ℂ[X] :=
  Matrix.trace (pencil A B ^ m)

omit [Fintype ι] [DecidableEq ι] in
theorem pencil_degree (A B : Matrix ι ι ℂ) (i j : ι) :
    ((pencil A B) i j).natDegree ≤ 1 := by
  unfold pencil
  apply natDegree_add_le_of_degree_le
  · simp
  · exact natDegree_mul_le.trans (by simp)

theorem power_degree (A B : Matrix ι ι ℂ) (m : ℕ) (i j : ι) :
    ((pencil A B ^ m) i j).natDegree ≤ m := by
  classical
  induction m generalizing i j with
  | zero =>
    simp only [pow_zero]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply natDegree_sum_le_of_forall_le
    intro k hk
    exact natDegree_mul_le.trans (Nat.add_le_add (ih i k) (pencil_degree A B k j))

theorem tracePower_degree (A B : Matrix ι ι ℂ) (m : ℕ) :
    (tracePower A B m).natDegree ≤ m := by
  unfold tracePower Matrix.trace
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact power_degree A B m i i

omit [Fintype ι] [DecidableEq ι] in
theorem pencil_eval (A B : Matrix ι ι ℂ) (u : ℂ) :
    (pencil A B).map (Polynomial.evalRingHom u) = A + u • B := by
  ext i j
  simp [pencil]
  exact mul_comm _ _

theorem tracePower_eval (A B : Matrix ι ι ℂ) (m : ℕ) (u : ℂ) :
    (tracePower A B m).eval u = Matrix.trace ((A + u • B) ^ m) := by
  change (Polynomial.evalRingHom u) (Matrix.trace (pencil A B ^ m)) = _
  rw [AddMonoidHom.map_trace]
  rw [Matrix.map_pow, pencil_eval]

theorem trace_conj_pow (M : Matrix ι ι ℂ) (U : (Matrix ι ι ℂ)ˣ)
    (ev : ι → ℂ) (h : M = (U : Matrix ι ι ℂ) * Matrix.diagonal ev * ((U⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ))
    (m : ℕ) :
    Matrix.trace (M ^ m) = ∑ i, ev i ^ m := by
  rw [h]
  have hp : (((U : Matrix ι ι ℂ) * Matrix.diagonal ev * ((U⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ)) ^ m) =
      (U : Matrix ι ι ℂ) * (Matrix.diagonal ev ^ m) * ((U⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((U⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) (U : Matrix ι ι ℂ), Units.inv_mul, Matrix.one_mul]
  rw [hp, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

theorem tracePower_roots (A B : Matrix ι ι ℂ) (u : ℂ) (m : ℕ)
    (U : (Matrix ι ι ℂ)ˣ) (ev : ι → ℂ)
    (h : A + u • B = (U : Matrix ι ι ℂ) * Matrix.diagonal ev * ((U⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ)) :
    (tracePower A B m).eval u = ∑ i, ev i ^ m := by
  rw [tracePower_eval]
  exact trace_conj_pow _ U ev h m

end
end OracleTracePower

#print axioms OracleTracePower.tracePower_degree
#print axioms OracleTracePower.tracePower_eval
#print axioms OracleTracePower.tracePower_roots

#print axioms OracleGramDescent.tupleDescent_eval
#print axioms OracleGramDescent.tupleDescent_degree

namespace OracleGramDescent
noncomputable section
open MvPolynomial
variable {b : Type*} [Fintype b] [DecidableEq b]
variable {ι : b → Type*} [∀ j, Fintype (ι j)]
variable {r : Type*} [Fintype r] [DecidableEq r]

omit [Fintype b] [DecidableEq b] in
theorem determinant_degree (B : Matrix r r (MvPolynomial (Option b) ℂ))
    (D : ℕ) (hB : ∀ i j, (B i j).totalDegree ≤ D) :
    B.det.totalDegree ≤ Fintype.card r * D := by
  classical
  rw [Matrix.det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro perm hp
  have hprod := MvPolynomial.totalDegree_finsetProd Finset.univ
    (fun i => B (perm i) i)
  have hprod' : (∏ i, B (perm i) i).totalDegree ≤ Fintype.card r * D :=
    hprod.trans (by simpa using (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hB (perm i) i)))
  rcases Int.units_eq_one_or (Equiv.Perm.sign perm) with h | h
  · simpa [h] using hprod'
  · simpa [h] using hprod'

def detPowerDescent (S : b → ℕ → ℂ[X])
    (B : Matrix r r (MvPolynomial (Option b) ℂ)) (m : ℕ) : ℂ[X] :=
  tupleDescent S (B.det ^ m)

omit [DecidableEq b] in
theorem detPowerDescent_degree (S : b → ℕ → ℂ[X])
    (hS : ∀ j m, (S j m).natDegree ≤ m)
    (B : Matrix r r (MvPolynomial (Option b) ℂ)) (D m : ℕ)
    (hB : ∀ i j, (B i j).totalDegree ≤ D) :
    (detPowerDescent S B m).natDegree ≤ m * (Fintype.card r * D) :=
  (tupleDescent_degree S hS _).trans ((MvPolynomial.totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left m (determinant_degree B D hB)))

theorem detPowerDescent_eval (S : b → ℕ → ℂ[X]) (u : ℂ)
    (root : ∀ j, ι j → ℂ)
    (hS : ∀ j m, (S j m).eval u = ∑ i, root j i ^ m)
    (B : Matrix r r (MvPolynomial (Option b) ℂ)) (m : ℕ) :
    (detPowerDescent S B m).eval u =
      ∑ a : ∀ j, ι j, ((B.map (MvPolynomial.eval (rootPoint u root a))).det) ^ m := by
  rw [detPowerDescent, tupleDescent_eval S u root hS]
  apply Finset.sum_congr rfl
  intro a ha
  rw [map_pow, RingHom.map_det]
  rfl

end
end OracleGramDescent

#print axioms OracleGramDescent.detPowerDescent_degree
#print axioms OracleGramDescent.detPowerDescent_eval
