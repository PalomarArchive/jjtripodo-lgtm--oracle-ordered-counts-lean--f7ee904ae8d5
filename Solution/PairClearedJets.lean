module
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Lean.Elab.Tactic.Omega

@[expose] public section

open scoped BigOperators
open MvPolynomial Matrix
noncomputable section

namespace OracleAffineDegree

variable {σ K : Type*} [CommRing K]

theorem pderiv_degree_drop (i : σ) (p : MvPolynomial σ K) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm => ?_
  have hc : (pderiv i p).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [coeff_pderiv] at hc
  have hcp : p.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro h
    exact hc (by rw [h,zero_mul])
  have hh := le_totalDegree (mem_support_iff.mpr hcp)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index] at hh
  · omega
  · rfl

theorem det_degree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (MvPolynomial σ K)) (d : ℕ)
    (hA : ∀ i j, (A i j).totalDegree ≤ d) : A.det.totalDegree ≤ Fintype.card ι*d := by
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro p _
  apply (totalDegree_smul_le _ _).trans
  apply (totalDegree_finsetProd _ _).trans
  calc
    (∑ i : ι, (A (p i) i).totalDegree) ≤ ∑ _ : ι, d := Finset.sum_le_sum (fun i _ => hA _ _)
    _ = _ := by simp

theorem adjugate_degree (n : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) (MvPolynomial σ K))
    (d : ℕ) (hA : ∀ i j, (A i j).totalDegree ≤ d) (i j : Fin (n+1)) :
    (A.adjugate i j).totalDegree ≤ n*d := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hconst : ((-1 : MvPolynomial σ K)^(j+i : ℕ)).totalDegree = 0 := by
    rw [show ((-1 : MvPolynomial σ K)^(j+i : ℕ)) = C ((-1 : K)^(j+i : ℕ)) by simp]
    exact totalDegree_C _
  apply (totalDegree_mul _ _).trans
  rw [hconst,zero_add]
  simpa using det_degree (A.submatrix j.succAbove i.succAbove) d (fun a b => hA _ _)

set_option linter.unusedSectionVars false
variable [Nontrivial K]
def affineEntry (a b c : K) : MvPolynomial (Fin 2) K :=
  C a + C b * X 0 + C c * X 1

theorem affineEntry_degree (a b c : K) : (affineEntry a b c).totalDegree ≤ 1 := by
  have hb : (C b * X (0 : Fin 2) : MvPolynomial (Fin 2) K).totalDegree ≤ 1 := by
    apply (totalDegree_mul _ _).trans
    simp
  have hc : (C c * X (1 : Fin 2) : MvPolynomial (Fin 2) K).totalDegree ≤ 1 := by
    apply (totalDegree_mul _ _).trans
    simp
  unfold affineEntry
  apply (totalDegree_add _ _).trans
  exact max_le (by
    apply (totalDegree_add _ _).trans
    simpa using hb) hc

def affinePencil {ι : Type*} [DecidableEq ι] (Q D : Matrix ι ι K) :
    Matrix ι ι (MvPolynomial (Fin 2) K) :=
  fun i j => affineEntry (-Q i j) (if i=j then 1 else 0) (-D i j)

theorem affine_pencil_det_degree (n : ℕ) (Q D : Matrix (Fin (n+1)) (Fin (n+1)) K) :
    (affinePencil Q D).det.totalDegree ≤ n+1 := by
  simpa using det_degree (affinePencil Q D) 1 (fun i j => affineEntry_degree _ _ _)

theorem affine_pencil_derivative_degree (n : ℕ) (Q D : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (i : Fin 2) : (pderiv i (affinePencil Q D).det).totalDegree ≤ n := by
  have h1 := pderiv_degree_drop i (affinePencil Q D).det
  have h2 := affine_pencil_det_degree n Q D
  omega

theorem affine_pencil_adjugate_degree (n : ℕ) (Q D : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (i j : Fin (n+1)) :
    ((affinePencil Q D).adjugate i j).totalDegree ≤ n := by
  simpa using adjugate_degree n (affinePencil Q D) 1 (fun i j => affineEntry_degree _ _ _) i j

theorem affine_pencil_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q D : Matrix ι ι K) (z u : K) :
    (affinePencil Q D).map (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then z else u)) =
      z • (1 : Matrix ι ι K) - (Q + u • D) := by
  ext i j
  by_cases h : i = j
  · simp [affinePencil,affineEntry,h,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply]
    ring
  · simp [affinePencil,affineEntry,h,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply]
    ring

theorem affine_det_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q D : Matrix ι ι K) (z u : K) :
    MvPolynomial.eval (fun i : Fin 2 => if i = 0 then z else u) (affinePencil Q D).det =
      (z • (1 : Matrix ι ι K) - (Q+u • D)).det := by
  rw [← affine_pencil_eval, RingHom.map_det]
  rfl

#print axioms pderiv_degree_drop
#print axioms det_degree
#print axioms adjugate_degree
#print axioms affine_pencil_derivative_degree
#print axioms affine_pencil_adjugate_degree
#print axioms affine_det_eval
end OracleAffineDegree

namespace OracleAffineDegree
open MvPolynomial Matrix
open scoped BigOperators
variable {K : Type*} [CommRing K]
noncomputable section
set_option linter.unusedSectionVars false

def specialize (u : K) : MvPolynomial (Fin 2) K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then Polynomial.X else Polynomial.C u)

theorem specialize_deriv (u : K) (p : MvPolynomial (Fin 2) K) :
    specialize u (pderiv 0 p) = (specialize u p).derivative := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [specialize]
  | add p q hp hq => simp [map_add,hp,hq]
  | mul_X p i hp =>
    simp only [pderiv_mul,map_add,map_mul,Polynomial.derivative_mul,hp]
    fin_cases i <;> simp [specialize,pderiv_X]

theorem specialize_eval (z u : K) (p : MvPolynomial (Fin 2) K) :
    Polynomial.eval z (specialize u p) = MvPolynomial.eval (fun i : Fin 2 => if i=0 then z else u) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [specialize]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    change Polynomial.eval z (MvPolynomial.eval₂ Polynomial.C (fun i : Fin 2 => if i=0 then Polynomial.X else Polynomial.C u) p) = _ at hp
    fin_cases i <;> simp [specialize] <;> rw [hp]

theorem specialize_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q D : Matrix ι ι K) (u : K) :
    specialize u (affinePencil Q D).det = (Q+u • D).charpoly := by
  rw [RingHom.map_det, Matrix.charpoly]
  congr 1
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    simp [specialize,affinePencil,affineEntry, Matrix.charmatrix_apply_eq, Matrix.add_apply,Matrix.smul_apply]
    ring
  · simp [specialize,affinePencil,affineEntry, Matrix.add_apply,Matrix.smul_apply,h]
    ring

theorem affine_pderiv_charpoly_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q D : Matrix ι ι K) (z u : K) :
    MvPolynomial.eval (fun i : Fin 2 => if i = 0 then z else u) (pderiv 0 (affinePencil Q D).det) =
      (Q+u • D).charpoly.derivative.eval z := by
  rw [← specialize_eval,specialize_deriv, specialize_charpoly]

theorem affine_adjugate_eval {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial K]
    (Q D : Matrix ι ι K) (z u : K) (i j : ι) :
    MvPolynomial.eval (fun k : Fin 2 => if k = 0 then z else u) ((affinePencil Q D).adjugate i j) =
      (z • (1 : Matrix ι ι K) - (Q+u • D)).adjugate i j := by
  rw [← affine_pencil_eval Q D z u]
  have he := RingHom.map_adjugate (MvPolynomial.eval (fun k : Fin 2 => if k=0 then z else u))
    (affinePencil Q D)
  exact congrFun (congrFun he i) j

#print axioms specialize_deriv
#print axioms specialize_charpoly
#print axioms affine_pderiv_charpoly_eval
#print axioms affine_adjugate_eval
end
end OracleAffineDegree

namespace OraclePairPolynomial
set_option maxHeartbeats 0
open MvPolynomial Matrix
open scoped BigOperators
noncomputable section

def e1 (i : Fin 2) : Fin 3 := if i = 0 then 1 else 0
def e2 (i : Fin 2) : Fin 3 := if i = 0 then 2 else 0

theorem e1_injective : Function.Injective e1 := by decide
theorem e2_injective : Function.Injective e2 := by decide

def point3 (u z w : ℂ) : Fin 3 → ℂ := ![u,z,w]

def lift1 (p : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 3) ℂ := rename e1 p
def lift2 (p : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 3) ℂ := rename e2 p

theorem lift1_eval (p : MvPolynomial (Fin 2) ℂ) (u z w : ℂ) :
    eval (point3 u z w) (lift1 p) = eval (fun i : Fin 2 => if i = 0 then z else u) p := by
  rw [lift1,eval_rename]
  congr
  funext i
  fin_cases i <;> simp [point3,e1]
theorem lift2_eval (p : MvPolynomial (Fin 2) ℂ) (u z w : ℂ) :
    eval (point3 u z w) (lift2 p) = eval (fun i : Fin 2 => if i = 0 then w else u) p := by
  rw [lift2,eval_rename]
  congr
  funext i
  fin_cases i <;> simp [point3,e2]

theorem lift1_pderiv_u (p : MvPolynomial (Fin 2) ℂ) :
    pderiv 0 (lift1 p) = lift1 (pderiv 1 p) := by
  exact pderiv_rename e1_injective 1 p
theorem lift1_pderiv_z (p : MvPolynomial (Fin 2) ℂ) :
    pderiv 1 (lift1 p) = lift1 (pderiv 0 p) := by
  exact pderiv_rename e1_injective 0 p
theorem lift2_pderiv_u (p : MvPolynomial (Fin 2) ℂ) :
    pderiv 0 (lift2 p) = lift2 (pderiv 1 p) := by
  exact pderiv_rename e2_injective 1 p
theorem lift2_pderiv_w (p : MvPolynomial (Fin 2) ℂ) :
    pderiv 2 (lift2 p) = lift2 (pderiv 0 p) := by
  exact pderiv_rename e2_injective 0 p

theorem lift1_pderiv_w (p : MvPolynomial (Fin 2) ℂ) :
    pderiv 2 (lift1 p) = 0 := by
  unfold lift1
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => fin_cases i <;> simp [e1,pderiv_X,hp]

theorem lift2_pderiv_z (p : MvPolynomial (Fin 2) ℂ) :
    pderiv 1 (lift2 p) = 0 := by
  unfold lift2
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => fin_cases i <;> simp [e2,pderiv_X,hp]

def pDen (P Q : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 3) ℂ :=
  lift1 (pderiv 0 P) * lift2 (pderiv 0 Q)

def pathWeight (P Q : MvPolynomial (Fin 2) ℂ) (i : Fin 3) : MvPolynomial (Fin 3) ℂ :=
  ![pDen P Q, -(lift1 (pderiv 1 P)*lift2 (pderiv 0 Q)),
    -(lift1 (pderiv 0 P)*lift2 (pderiv 1 Q))] i

def expWeight (P Q : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 3) ℂ :=
  pathWeight P Q 1+pathWeight P Q 2

theorem pathWeight_degree (P Q : MvPolynomial (Fin 2) ℂ) (n m : ℕ)
    (hP : ∀ i, (pderiv i P).totalDegree ≤ n) (hQ : ∀ i, (pderiv i Q).totalDegree ≤ m) :
    (pDen P Q).totalDegree ≤ n+m ∧ (∀ i, (pathWeight P Q i).totalDegree ≤ n+m) ∧
      (expWeight P Q).totalDegree ≤ n+m := by
  have h1 (i : Fin 2) : (lift1 (pderiv i P)).totalDegree ≤ n :=
    (totalDegree_rename_le _ _).trans (hP i)
  have h2 (i : Fin 2) : (lift2 (pderiv i Q)).totalDegree ≤ m :=
    (totalDegree_rename_le _ _).trans (hQ i)
  have hp (i j : Fin 2) : (lift1 (pderiv i P)*lift2 (pderiv j Q)).totalDegree ≤ n+m :=
    (totalDegree_mul _ _).trans (Nat.add_le_add (h1 i) (h2 j))
  have hd : (pDen P Q).totalDegree ≤ n+m := hp 0 0
  have hw (i : Fin 3) : (pathWeight P Q i).totalDegree ≤ n+m := by
    fin_cases i
    · exact hd
    · change (-(lift1 (pderiv 1 P)*lift2 (pderiv 0 Q))).totalDegree ≤ n+m
      simpa only [totalDegree_neg] using hp 1 0
    · change (-(lift1 (pderiv 0 P)*lift2 (pderiv 1 Q))).totalDegree ≤ n+m
      simpa only [totalDegree_neg] using hp 0 1
  refine ⟨hd,hw,?_⟩
  exact (totalDegree_add _ _).trans (max_le (hw 1) (hw 2))

#print axioms lift1_eval
#print axioms lift2_eval
#print axioms lift1_pderiv_u
#print axioms lift1_pderiv_z
#print axioms lift1_pderiv_w
#print axioms lift2_pderiv_u
#print axioms lift2_pderiv_z
#print axioms lift2_pderiv_w
#print axioms pathWeight_degree
end
end OraclePairPolynomial

namespace OraclePairPolynomial
open MvPolynomial Matrix OracleAffineDegree
open scoped BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pairNumerator (α : ι → ℂ) (A B C D : Matrix ι ι ℂ) : MvPolynomial (Fin 3) ℂ :=
  ∑ i, ∑ j, ∑ k, MvPolynomial.C (α i) * lift1 ((affinePencil A B).adjugate i k) *
    lift2 ((affinePencil C D).adjugate k j)

theorem pairNumerator_degree (n : ℕ) (α : Fin (n+1) → ℂ) (A B C D : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    (pairNumerator α A B C D).totalDegree ≤ n+n := by
  unfold pairNumerator
  apply totalDegree_finsetSum_le
  intro i _
  apply totalDegree_finsetSum_le
  intro j _
  apply totalDegree_finsetSum_le
  intro k _
  apply (totalDegree_mul _ _).trans
  have h1 := (totalDegree_rename_le e1 ((affinePencil A B).adjugate i k)).trans
    (affine_pencil_adjugate_degree n A B i k)
  have h2 := (totalDegree_rename_le e2 ((affinePencil C D).adjugate k j)).trans
    (affine_pencil_adjugate_degree n C D k j)
  have h3 := totalDegree_mul (MvPolynomial.C (α i)) (lift1 ((affinePencil A B).adjugate i k))
  rw [totalDegree_C,zero_add] at h3
  exact Nat.add_le_add (h3.trans h1) h2

theorem pairNumerator_eval (α : ι → ℂ) (A B C D : Matrix ι ι ℂ) (u z w : ℂ) :
    eval (point3 u z w) (pairNumerator α A B C D) =
      ∑ i, ∑ j, ∑ k, α i * (z • (1:Matrix ι ι ℂ)-(A+u • B)).adjugate i k *
        (w • (1:Matrix ι ι ℂ)-(C+u • D)).adjugate k j := by
  unfold pairNumerator
  simp only [map_sum,map_mul,eval_C, lift1_eval,lift2_eval,affine_adjugate_eval]

theorem pairDen_eval (A B C D : Matrix ι ι ℂ) (u z w : ℂ) :
    eval (point3 u z w) (pDen (affinePencil A B).det (affinePencil C D).det) =
      (A+u • B).charpoly.derivative.eval z * (C+u • D).charpoly.derivative.eval w := by
  unfold pDen
  simp only [map_mul,lift1_eval,lift2_eval,affine_pderiv_charpoly_eval]

#print axioms pairNumerator_degree
#print axioms pairNumerator_eval
#print axioms pairDen_eval
end
end OraclePairPolynomial


open scoped BigOperators
open MvPolynomial
namespace OraclePolynomialCutoff
variable {σ K : Type*} [CommRing K]

theorem pderiv_degree_le (i : σ) (p : MvPolynomial σ K) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm => ?_
  have hc : (pderiv i p).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [coeff_pderiv] at hc
  have hcp : p.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro h
    exact hc (by rw [h,zero_mul])
  have hh := le_totalDegree (mem_support_iff.mpr hcp)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index] at hh
  · omega
  · rfl

noncomputable def weightedDeriv [Fintype σ] (Q : σ → MvPolynomial σ K) (p : MvPolynomial σ K) :
    MvPolynomial σ K := ∑ i, Q i * pderiv i p

theorem weighted_degree [Fintype σ] (Q : σ → MvPolynomial σ K)
    (p : MvPolynomial σ K) (h : ℕ) (hQ : ∀ i, (Q i).totalDegree ≤ h) :
    (weightedDeriv Q p).totalDegree ≤ p.totalDegree+h := by
  unfold weightedDeriv
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by
    have hp := pderiv_degree_le i p
    have hq := hQ i
    omega)

noncomputable def numeratorStep [Fintype σ] (Q : σ → MvPolynomial σ K)
    (L E : MvPolynomial σ K) (m : ℕ) (C : MvPolynomial σ K) :
    MvPolynomial σ K :=
  L * weightedDeriv Q C - (m : K) • (weightedDeriv Q L * C) + L * E * C

theorem numerator_step_degree [Fintype σ] (Q : σ → MvPolynomial σ K)
    (L E C : MvPolynomial σ K) (m h d : ℕ)
    (hQ : ∀ i, (Q i).totalDegree ≤ h) (hL : L.totalDegree ≤ h)
    (hE : E.totalDegree ≤ h) (hC : C.totalDegree ≤ d) :
    (numeratorStep Q L E m C).totalDegree ≤ d+2*h := by
  have h1 : (L * weightedDeriv Q C).totalDegree ≤ d+2*h :=
    (totalDegree_mul _ _).trans (by
      have hh := weighted_degree Q C h hQ
      omega)
  have h2 : ((m : K) • (weightedDeriv Q L * C)).totalDegree ≤ d+2*h :=
    (totalDegree_smul_le _ _).trans ((totalDegree_mul _ _).trans (by
      have hh := weighted_degree Q L h hQ
      omega))
  have h3 : (L * E * C).totalDegree ≤ d+2*h :=
    (totalDegree_mul _ _).trans (by
      have hh := totalDegree_mul L E
      omega)
  unfold numeratorStep
  exact (totalDegree_add _ _).trans (max_le (by
    exact (totalDegree_sub _ _).trans (max_le h1 h2)) h3)

noncomputable def numeratorIterate [Fintype σ] (Q : σ → MvPolynomial σ K)
    (L E A : MvPolynomial σ K) : ℕ → MvPolynomial σ K
  | 0 => A
  | k+1 => numeratorStep Q L E (2*k+1) (numeratorIterate Q L E A k)

theorem numerator_iterate_degree [Fintype σ] (Q : σ → MvPolynomial σ K)
    (L E A : MvPolynomial σ K) (h : ℕ) (hQ : ∀ i, (Q i).totalDegree ≤ h)
    (hL : L.totalDegree ≤ h) (hE : E.totalDegree ≤ h)
    (hA : A.totalDegree ≤ h) (k : ℕ) :
    (numeratorIterate Q L E A k).totalDegree ≤ (2*k+1)*h := by
  induction k with
  | zero => simpa [numeratorIterate] using hA
  | succ k ih =>
    change (numeratorStep Q L E (2*k+1) (numeratorIterate Q L E A k)).totalDegree
      ≤ (2*(k+1)+1)*h
    have hs := numerator_step_degree Q L E (numeratorIterate Q L E A k)
      (2*k+1) h ((2*k+1)*h) hQ hL hE ih
    simpa [Nat.add_mul, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs

#print axioms pderiv_degree_le
#print axioms weighted_degree
#print axioms numerator_step_degree
#print axioms numerator_iterate_degree
end OraclePolynomialCutoff

namespace OraclePolynomialCutoff
open MvPolynomial Filter
open scoped BigOperators Topology
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
noncomputable section

theorem polynomial_path_hasDerivAt (p : MvPolynomial σ ℂ)
    (g : σ → ℂ → ℂ) (v : σ → ℂ) (x : ℂ)
    (hg : ∀ i, HasDerivAt (g i) (v i) x) :
    HasDerivAt (fun u => aeval (fun i => g i u) p)
      (∑ i, v i * aeval (fun j => g j x) (pderiv i p)) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [hasDerivAt_const]
  | add p q hp hq =>
    simp only [map_add,mul_add,Finset.sum_add_distrib]
    exact hp.fun_add hq
  | mul_X p j hp =>
    have he : (∑ i, v i * aeval (fun k => g k x) (pderiv i (p*X j))) =
        (∑ i, v i * aeval (fun k => g k x) (pderiv i p))*g j x +
           aeval (fun k => g k x) p * v j := by
      simp only [pderiv_mul,map_add,map_mul,aeval_X,pderiv_X,mul_add,Finset.sum_add_distrib]
      simp only [← mul_assoc]
      rw [← Finset.sum_mul]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
        ring
      · intro i _ hi
        simp [Ne.symm hi]
      · simp
    rw [he]
    simpa only [map_mul,aeval_X] using hp.fun_mul (hg j)

theorem weighted_path_hasDerivAt (p : MvPolynomial σ ℂ)
    (g : σ → ℂ → ℂ) (v : σ → ℂ) (x : ℂ)
    (Q : σ → MvPolynomial σ ℂ) (L : MvPolynomial σ ℂ)
    (hg : ∀ i, HasDerivAt (g i) (v i) x)
    (hL : aeval (fun i => g i x) L ≠ 0)
    (hQ : ∀ i, v i * aeval (fun j => g j x) L = aeval (fun j => g j x) (Q i)) :
    HasDerivAt (fun u => aeval (fun i => g i u) p)
      (aeval (fun i => g i x) (weightedDeriv Q p) / aeval (fun i => g i x) L) x := by
  have h := polynomial_path_hasDerivAt p g v x hg
  convert h using 1
  unfold weightedDeriv
  simp only [map_sum,map_mul]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hQ i]
  field_simp

theorem cleared_term_derivative (Q : σ → MvPolynomial σ ℂ)
    (L E C : MvPolynomial σ ℂ) (m : ℕ) (g : σ → ℂ → ℂ) (v : σ → ℂ) (x : ℂ)
    (e : ℂ → ℂ) (ev : ℂ) (he : HasDerivAt e ev x)
    (hg : ∀ i, HasDerivAt (g i) (v i) x)
    (hL : aeval (fun i => g i x) L ≠ 0)
    (hQ : ∀ i, v i * aeval (fun j => g j x) L = aeval (fun j => g j x) (Q i))
    (hE : ev * aeval (fun i => g i x) L = aeval (fun i => g i x) E)
    (hm : 0 < m) :
    HasDerivAt
      (fun u => Complex.exp (e u) * aeval (fun i => g i u) C / (aeval (fun i => g i u) L)^m)
      (Complex.exp (e x) * aeval (fun i => g i x) (numeratorStep Q L E m C) /
        (aeval (fun i => g i x) L)^(m+2)) x := by
  have hC := weighted_path_hasDerivAt C g v x Q L hg hL hQ
  have hL' := weighted_path_hasDerivAt L g v x Q L hg hL hQ
  have hExp := he.cexp
  have hf := (hExp.mul hC).div (hL'.pow m) (pow_ne_zero _ hL)
  convert hf using 1
  unfold numeratorStep
  simp only [map_sub,map_add,map_mul,map_smul,smul_eq_mul,Pi.mul_apply,Pi.pow_apply]
  rw [show ev = (aeval (fun i => g i x) E)/(aeval (fun i => g i x) L) by
    exact (eq_div_iff hL).mpr hE]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [Nat.succ_sub_one, pow_succ]
  field_simp [hL]
  ring

#print axioms polynomial_path_hasDerivAt
#print axioms weighted_path_hasDerivAt
#print axioms cleared_term_derivative
end
end OraclePolynomialCutoff

namespace OraclePolynomialCutoff
open MvPolynomial Filter
open scoped BigOperators Topology
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
noncomputable section

theorem cleared_iterated_deriv (Q : σ → MvPolynomial σ ℂ)
    (L E C : MvPolynomial σ ℂ) (g v : σ → ℂ → ℂ) (e ev : ℂ → ℂ)
    (s : Set ℂ) (hs : IsOpen s)
    (he : ∀ x ∈ s, HasDerivAt e (ev x) x)
    (hg : ∀ x ∈ s, ∀ i, HasDerivAt (g i) (v i x) x)
    (hL : ∀ x ∈ s, aeval (fun i => g i x) L ≠ 0)
    (hQ : ∀ x ∈ s, ∀ i, v i x * aeval (fun j => g j x) L = aeval (fun j => g j x) (Q i))
    (hE : ∀ x ∈ s, ev x * aeval (fun i => g i x) L = aeval (fun i => g i x) E) :
    ∀ (k : ℕ) (x : ℂ), x ∈ s →
      iteratedDeriv k (fun u => Complex.exp (e u) * aeval (fun i => g i u) C / aeval (fun i => g i u) L) x =
      Complex.exp (e x) * aeval (fun i => g i x) (numeratorIterate Q L E C k) /
        (aeval (fun i => g i x) L)^(2*k+1) := by
  intro k
  induction k with
  | zero => intro x _; simp [iteratedDeriv_zero,numeratorIterate]
  | succ k ih =>
    intro x hx
    have h := cleared_term_derivative Q L E (numeratorIterate Q L E C k) (2*k+1) g
      (fun i => v i x) x e (ev x) (he x hx) (hg x hx) (hL x hx) (hQ x hx) (hE x hx) (by omega)
    have heq : iteratedDeriv k (fun u => Complex.exp (e u) * aeval (fun i => g i u) C / aeval (fun i => g i u) L) =ᶠ[𝓝 x]
      (fun u => Complex.exp (e u) * aeval (fun i => g i u) (numeratorIterate Q L E C k) /
        (aeval (fun i => g i u) L)^(2*k+1)) :=
      Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ s from hs.mem_nhds hx) (fun y hy => ih y hy)
    have heq' := h.congr_of_eventuallyEq heq
    rw [iteratedDeriv_succ, heq'.deriv]
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega]
    rfl

#print axioms cleared_iterated_deriv
end
end OraclePolynomialCutoff

namespace OraclePairPolynomial
open MvPolynomial Matrix OraclePolynomialCutoff Filter Set
open scoped BigOperators Topology
noncomputable section

def paths (z w : ℂ → ℂ) (i : Fin 3) (u : ℂ) : ℂ := point3 u (z u) (w u) i

def velocities (z w : ℂ → ℂ) (i : Fin 3) (u : ℂ) : ℂ := point3 1 (deriv z u) (deriv w u) i

theorem path_derivative (z w : ℂ → ℂ) (u : ℂ)
    (hz : DifferentiableAt ℂ z u) (hw : DifferentiableAt ℂ w u) (i : Fin 3) :
    HasDerivAt (paths z w i) (velocities z w i u) u := by
  fin_cases i
  · exact hasDerivAt_id u
  · exact hz.hasDerivAt
  · exact hw.hasDerivAt

theorem root_path_velocity (P Q : MvPolynomial (Fin 2) ℂ) (z w : ℂ → ℂ) (u : ℂ)
    (hz : DifferentiableAt ℂ z u) (hw : DifferentiableAt ℂ w u)
    (hP : ∀ᶠ x in 𝓝 u, eval (point3 x (z x) (w x)) (lift1 P) = 0)
    (hQ : ∀ᶠ x in 𝓝 u, eval (point3 x (z x) (w x)) (lift2 Q) = 0) :
    ∀ i, velocities z w i u * aeval (fun j => paths z w j u) (pDen P Q) =
      aeval (fun j => paths z w j u) (pathWeight P Q i) := by
  let g := paths z w
  let v := fun i => velocities z w i u
  let e : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] ℂ := aeval (fun j => g j u) 
  have hpd := polynomial_path_hasDerivAt (lift1 P) g v u (path_derivative z w u hz hw)
  have hqd := polynomial_path_hasDerivAt (lift2 Q) g v u (path_derivative z w u hz hw)
  have h0P := hpd.unique ((hasDerivAt_const (x := u) (c := (0:ℂ))).congr_of_eventuallyEq hP)
  have h0Q := hqd.unique ((hasDerivAt_const (x := u) (c := (0:ℂ))).congr_of_eventuallyEq hQ)
  change (∑ i, v i * e (pderiv i (lift1 P))) = 0 at h0P
  change (∑ i, v i * e (pderiv i (lift2 Q))) = 0 at h0Q
  rw [Fin.sum_univ_three,lift1_pderiv_u,lift1_pderiv_z,lift1_pderiv_w,map_zero,mul_zero,add_zero] at h0P
  rw [Fin.sum_univ_three,lift2_pderiv_u,lift2_pderiv_z,lift2_pderiv_w,map_zero,mul_zero,add_zero] at h0Q
  change 1*e (lift1 (pderiv 1 P)) + deriv z u * e (lift1 (pderiv 0 P)) = 0 at h0P
  change 1*e (lift2 (pderiv 1 Q)) + deriv w u * e (lift2 (pderiv 0 Q)) = 0 at h0Q
  have hz' : deriv z u * e (lift1 (pderiv 0 P)) = -(e (lift1 (pderiv 1 P))) := by linear_combination h0P
  have hw' : deriv w u * e (lift2 (pderiv 0 Q)) = -(e (lift2 (pderiv 1 Q))) := by linear_combination h0Q
  intro i
  change v i * e (pDen P Q) = e (pathWeight P Q i)
  fin_cases i
  · change 1 * e (pDen P Q) = e (pDen P Q)
    ring
  · change deriv z u * e (pDen P Q) = e (-(lift1 (pderiv 1 P)*lift2 (pderiv 0 Q)))
    unfold pDen
    simp only [map_mul,map_neg]
    rw [← mul_assoc,hz']
    ring
  · change deriv w u * e (pDen P Q) = e (-(lift1 (pderiv 0 P)*lift2 (pderiv 1 Q)))
    unfold pDen
    simp only [map_mul,map_neg]
    calc
      _ = e (lift1 (pderiv 0 P)) * (deriv w u * e (lift2 (pderiv 0 Q))) := by ring
      _ = _ := by rw [hw']; ring

theorem pair_cleared_jets (P Q : MvPolynomial (Fin 2) ℂ) (C : MvPolynomial (Fin 3) ℂ)
    (z w : ℂ → ℂ) (s : Set ℂ) (hs : IsOpen s)
    (hz : ∀ u ∈ s, DifferentiableAt ℂ z u)
    (hw : ∀ u ∈ s, DifferentiableAt ℂ w u)
    (hP : ∀ u ∈ s, eval (point3 u (z u) (w u)) (lift1 P) = 0)
    (hQ : ∀ u ∈ s, eval (point3 u (z u) (w u)) (lift2 Q) = 0)
    (hL : ∀ u ∈ s, eval (point3 u (z u) (w u)) (pDen P Q) ≠ 0)
    (k : ℕ) (u : ℂ) (hu : u ∈ s) :
    iteratedDeriv k (fun x => Complex.exp (z x+w x) * eval (point3 x (z x) (w x)) C /
      eval (point3 x (z x) (w x)) (pDen P Q)) u =
      Complex.exp (z u+w u) * eval (point3 u (z u) (w u))
        (numeratorIterate (pathWeight P Q) (pDen P Q) (expWeight P Q) C k) /
      (eval (point3 u (z u) (w u)) (pDen P Q))^(2*k+1) := by
  have hvel (x : ℂ) (hx : x ∈ s) := root_path_velocity P Q z w x (hz x hx) (hw x hx)
    (Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ s from hs.mem_nhds hx) (fun y hy => hP y hy))
    (Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ s from hs.mem_nhds hx) (fun y hy => hQ y hy))
  have hExp (x : ℂ) (hx : x ∈ s) :
      (deriv z x+deriv w x)*aeval (fun i => paths z w i x) (pDen P Q) =
        aeval (fun i => paths z w i x) (expWeight P Q) := by
    unfold expWeight
    rw [map_add,add_mul]
    exact congrArg₂ (·+·) (hvel x hx 1) (hvel x hx 2)
  exact cleared_iterated_deriv (pathWeight P Q) (pDen P Q) (expWeight P Q) C
    (paths z w) (velocities z w) (fun x => z x+w x) (fun x => deriv z x+deriv w x) s hs
    (fun x hx => (hz x hx).hasDerivAt.fun_add (hw x hx).hasDerivAt)
    (fun x hx => path_derivative z w x (hz x hx) (hw x hx))
    hL hvel hExp k u hu

#print axioms path_derivative
#print axioms root_path_velocity
#print axioms pair_cleared_jets
end
end OraclePairPolynomial
