module
public import Solution.ActualMinorPoly
public import Solution.ColumnJets
public import Solution.LocalGauge
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

namespace OracleActualChartGauge
open OracleClearedColumns OracleActualMinorPolynomials OracleLocalWronskian OracleSpectral
open MvPolynomial Matrix Filter Set
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 500000

def termJet {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) (r : ℕ) (u : ℂ)
    (z w : ∀ b, Fin (n b+1) → ℂ) : Matrix (Fin r) (Terms n) ℂ :=
  fun k t => jetValue (m t.1) k.val u (z t.1 t.2.1) (w t.1 t.2.2)

def termScale {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) (r : ℕ) (u : ℂ)
    (z w : ∀ b, Fin (n b+1) → ℂ) (t : Terms n) : ℂ :=
  scale (m t.1) r u (z t.1 t.2.1) (w t.1 t.2.2)

def allDen {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) (u : ℂ)
    (z w : ∀ b, Fin (n b+1) → ℂ) : Prop :=
  ∀ t : Terms n, MvPolynomial.eval (OraclePairPolynomial.point3 u (z t.1 t.2.1) (w t.1 t.2.2)) (L (m t.1)) ≠ 0

theorem numeric_scaled {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) (r : ℕ) (u : ℂ)
    (z w : ∀ b, Fin (n b+1) → ℂ) (hd : allDen m u z w) (e : Fin r → Terms n) :
    numericMatrix m u z w e = (termJet m r u z w).submatrix id e *
      Matrix.diagonal (fun j => termScale m r u z w (e j)) := by
  ext k j
  rw [Matrix.mul_diagonal]
  exact Bpoly_eval_point (m (e j).1) r k u _ _ (hd (e j))

theorem numeric_det_zero_iff {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) (r : ℕ) (u : ℂ)
    (z w : ∀ b, Fin (n b+1) → ℂ) (hd : allDen m u z w) (e : Fin r → Terms n) :
    (numericMatrix m u z w e).det = 0 ↔ ((termJet m r u z w).submatrix id e).det = 0 := by
  rw [numeric_scaled m r u z w hd e,Matrix.det_mul,Matrix.det_diagonal]
  have hprod : ∏ j : Fin r, termScale m r u z w (e j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => scale_nonzero _ _ _ _ _ (hd (e j))
  exact mul_eq_zero_iff_right hprod

def termF {n : Bool → ℕ} (m : ∀ b, PencilPair (n b))
    (z w : ∀ b, Fin (n b+1) → ℂ → ℂ) (t : Terms n) (x : ℂ) : ℂ :=
  F (m t.1) x (z t.1 t.2.1 x) (w t.1 t.2.2 x)

def diffF {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) (x : ℂ) : ℂ :=
  pairExpRead (m false).α ((m false).A+x • (m false).B) ((m false).C+x • (m false).D) -
  pairExpRead (m true).α ((m true).A+x • (m true).B) ((m true).C+x • (m true).D)

def weight {n : Bool → ℕ} (t : Terms n) : ℂ := if t.1=false then 1 else -1

theorem diffF_sum {n : Bool → ℕ} (m : ∀ b, PencilPair (n b))
    (z w : ∀ b, Fin (n b+1) → ℂ) (x : ℂ)
    (hz : ∀ b, Function.Injective (z b)) (hw : ∀ b, Function.Injective (w b))
    (hP : ∀ b i, ((m b).A+x • (m b).B).charpoly.IsRoot (z b i))
    (hQ : ∀ b i, ((m b).C+x • (m b).D).charpoly.IsRoot (w b i)) :
    diffF m x = ∑ t : Terms n, weight t * F (m t.1) x (z t.1 t.2.1) (w t.1 t.2.2) := by
  unfold diffF
  rw [spectral_sum_actual _ _ _ _ (hz false) (hw false) (hP false) (hQ false),
    spectral_sum_actual _ _ _ _ (hz true) (hw true) (hP true) (hQ true)]
  change _ = ∑ t : (Σ b : Bool, Fin (n b+1) × Fin (n b+1)), weight t * _
  rw [Fintype.sum_sigma]
  rw [Fintype.sum_bool]
  simp [weight,Fintype.sum_prod_type,sub_eq_add_neg,add_comm]

theorem chart_jet_eq {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) (r : ℕ)
    (z w : ∀ b, Fin (n b+1) → ℂ → ℂ) (s : Set ℂ) (hs : IsOpen s)
    (hz : ∀ u ∈ s, ∀ b i, DifferentiableAt ℂ (z b i) u)
    (hw : ∀ u ∈ s, ∀ b i, DifferentiableAt ℂ (w b i) u)
    (hP : ∀ u ∈ s, ∀ b i, ((m b).A+u • (m b).B).charpoly.IsRoot (z b i u))
    (hQ : ∀ u ∈ s, ∀ b i, ((m b).C+u • (m b).D).charpoly.IsRoot (w b i u))
    (hL : ∀ u ∈ s, allDen m u (fun b i => z b i u) (fun b i => w b i u))
    (u : ℂ) (hu : u ∈ s) :
    jetMatrix r (termF m z w) u = termJet m r u (fun b i => z b i u) (fun b i => w b i u) := by
  ext k t
  exact jetValue_actual (m t.1) (z t.1 t.2.1) (w t.1 t.2.2) s hs
    (fun u hu => hz u hu _ _) (fun u hu => hw u hu _ _)
    (fun u hu => hP u hu _ _) (fun u hu => hQ u hu _ _)
    (fun u hu => hL u hu t) k.val u hu

theorem numeric_extension_zero {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) (r : ℕ)
    (z w : ∀ b, Fin (n b+1) → ℂ) (u : ℂ)
    (hd : allDen m u z w)
    (hzero : ∀ e : Fin (r+1) → Terms n, (numericMatrix m u z w e).det = 0)
    (e : Fin r → Terms n) (t : Terms n) :
    ((termJet m (r+1) u z w).submatrix
      (finSumFinEquiv : Fin r ⊕ Fin 1 ≃ Fin (r+1))
      (Sum.elim e (fun _ : Fin 1 => t))).det = 0 := by
  let E := (Sum.elim e (fun _ : Fin 1 => t)) ∘ (finSumFinEquiv : Fin r ⊕ Fin 1 ≃ Fin (r+1)).symm
  have hh := (numeric_det_zero_iff m (r+1) u z w hd E).mp (hzero E)
  have he : (termJet m (r+1) u z w).submatrix (finSumFinEquiv : Fin r ⊕ Fin 1 ≃ Fin (r+1))
      (Sum.elim e (fun _ : Fin 1 => t)) =
      ((termJet m (r+1) u z w).submatrix id E).submatrix
       (finSumFinEquiv : Fin r ⊕ Fin 1 ≃ Fin (r+1))
       (finSumFinEquiv : Fin r ⊕ Fin 1 ≃ Fin (r+1)) := by
    ext i j
    simp [Matrix.submatrix,E,Function.comp_apply]
  rw [he,Matrix.det_submatrix_equiv_self,hh]

#print axioms numeric_scaled
#print axioms numeric_det_zero_iff
#print axioms diffF_sum
#print axioms chart_jet_eq
#print axioms numeric_extension_zero
end
end OracleActualChartGauge
