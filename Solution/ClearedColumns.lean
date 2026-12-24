module
public import Solution.PairClearedJets
public import Solution.RootChart

@[expose] public section

namespace OracleClearedColumns
open MvPolynomial Matrix OraclePairPolynomial OraclePolynomialCutoff OracleAffineDegree OracleSpectral
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0

structure PencilPair (n : ℕ) where
  α : Fin (n+1) → ℂ
  A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ
  B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ
  C : Matrix (Fin (n+1)) (Fin (n+1)) ℂ
  D : Matrix (Fin (n+1)) (Fin (n+1)) ℂ

def P {n : ℕ} (m : PencilPair n) := (affinePencil m.A m.B).det
def Q {n : ℕ} (m : PencilPair n) := (affinePencil m.C m.D).det
def L {n : ℕ} (m : PencilPair n) := pDen (P m) (Q m)
def W {n : ℕ} (m : PencilPair n) := pathWeight (P m) (Q m)
def E {n : ℕ} (m : PencilPair n) := expWeight (P m) (Q m)
def N {n : ℕ} (m : PencilPair n) := pairNumerator m.α m.A m.B m.C m.D

def F {n : ℕ} (m : PencilPair n) (u z w : ℂ) : ℂ :=
  Complex.exp (z+w) * eval (point3 u z w) (N m) / eval (point3 u z w) (L m)

theorem F_eq_spectral {n : ℕ} (m : PencilPair n) (u z w : ℂ) :
    F m u z w = Complex.exp (z+w) *
      matrixRead m.α (spectralProjector (m.A+u • m.B) z * spectralProjector (m.C+u • m.D) w) := by
  unfold F N L P Q
  rw [pairNumerator_eval,pairDen_eval]
  unfold spectralProjector
  simp only [Matrix.smul_mul,Matrix.mul_smul,map_smul,smul_eq_mul]
  have hread : matrixRead m.α ((z • (1:Matrix (Fin (n+1)) (Fin (n+1)) ℂ) - (m.A+u • m.B)).adjugate *
        (w • (1:Matrix (Fin (n+1)) (Fin (n+1)) ℂ) - (m.C+u • m.D)).adjugate) =
      ∑ i, ∑ j, ∑ k, m.α i * (z • (1:Matrix (Fin (n+1)) (Fin (n+1)) ℂ) - (m.A+u • m.B)).adjugate i k *
        (w • (1:Matrix (Fin (n+1)) (Fin (n+1)) ℂ) - (m.C+u • m.D)).adjugate k j := by
    change (∑ i, ∑ j, m.α i * _) = _
    simp only [Matrix.mul_apply,Finset.mul_sum,mul_assoc]
  rw [hread,div_eq_mul_inv,mul_inv]
  ring

theorem spectral_sum_actual {n : ℕ} (m : PencilPair n) (u : ℂ)
    (z w : Fin (n+1) → ℂ) (hz : Function.Injective z) (hw : Function.Injective w)
    (h1 : ∀ i, (m.A+u • m.B).charpoly.IsRoot (z i))
    (h2 : ∀ i, (m.C+u • m.D).charpoly.IsRoot (w i)) :
    pairExpRead m.α (m.A+u • m.B) (m.C+u • m.D) =
      ∑ i, ∑ j, F m u (z i) (w j) := by
  rw [pairExpRead_spectral _ _ _ z w hz hw h1 h2]
  simp only [F_eq_spectral]

def Bpoly {n : ℕ} (m : PencilPair n) (r : ℕ) (k : Fin r) : MvPolynomial (Fin 3) ℂ :=
  numeratorIterate (W m) (L m) (E m) (N m) k.val * (L m)^(2*(r-1-k.val))

theorem Bpoly_degree {n : ℕ} (m : PencilPair n) (r : ℕ) (k : Fin r) :
    (Bpoly m r k).totalDegree ≤ (2*r-1)*(n+n) := by
  obtain ⟨hL,hW,hE⟩ := pathWeight_degree (P m) (Q m) n n
    (fun i => affine_pencil_derivative_degree n m.A m.B i)
    (fun i => affine_pencil_derivative_degree n m.C m.D i)
  have hC : (N m).totalDegree ≤ n+n := pairNumerator_degree n m.α m.A m.B m.C m.D
  have hN := numerator_iterate_degree (W m) (L m) (E m) (N m) (n+n) hW hL hE hC k.val
  unfold Bpoly
  apply (totalDegree_mul _ _).trans
  have hp := (totalDegree_pow (L m) (2*(r-1-k.val))).trans (Nat.mul_le_mul_left _ hL)
  have he : 2*k.val+1+2*(r-1-k.val) = 2*r-1 := by omega
  exact (Nat.add_le_add hN hp).trans (by rw [← Nat.add_mul,he])

theorem Bpoly_eval {n : ℕ} (m : PencilPair n) (r : ℕ) (k : Fin r)
    (z w : ℂ → ℂ) (s : Set ℂ) (hs : IsOpen s)
    (hz : ∀ u ∈ s, DifferentiableAt ℂ z u)
    (hw : ∀ u ∈ s, DifferentiableAt ℂ w u)
    (hP : ∀ u ∈ s, (m.A+u • m.B).charpoly.IsRoot (z u))
    (hQ : ∀ u ∈ s, (m.C+u • m.D).charpoly.IsRoot (w u))
    (hL : ∀ u ∈ s, eval (point3 u (z u) (w u)) (L m) ≠ 0)
    (u : ℂ) (hu : u ∈ s) :
    eval (point3 u (z u) (w u)) (Bpoly m r k) =
      iteratedDeriv k.val (fun x => F m x (z x) (w x)) u *
        (eval (point3 u (z u) (w u)) (L m))^(2*r-1) / Complex.exp (z u+w u) := by
  have h1 (x : ℂ) (hx : x ∈ s) :
      eval (point3 x (z x) (w x)) (lift1 (P m)) = 0 := by
    rw [lift1_eval,P,affine_det_eval,Matrix.smul_one_eq_diagonal,← Matrix.scalar_apply,← Matrix.eval_charpoly]
    exact hP x hx
  have h2 (x : ℂ) (hx : x ∈ s) :
      eval (point3 x (z x) (w x)) (lift2 (Q m)) = 0 := by
    rw [lift2_eval,Q,affine_det_eval,Matrix.smul_one_eq_diagonal,← Matrix.scalar_apply,← Matrix.eval_charpoly]
    exact hQ x hx
  have h := pair_cleared_jets (P m) (Q m) (N m) z w s hs hz hw h1 h2 hL k.val u hu
  change iteratedDeriv k.val (fun x => F m x (z x) (w x)) u =
    Complex.exp (z u+w u)* eval (point3 u (z u) (w u))
      (numeratorIterate (W m) (L m) (E m) (N m) k.val) /
      (eval (point3 u (z u) (w u)) (L m))^(2*k.val+1) at h
  rw [h]
  unfold Bpoly
  simp only [map_mul,map_pow]
  have he : 2*r-1 = (2*k.val+1)+2*(r-1-k.val) := by omega
  rw [he,pow_add]
  field_simp [hL u hu,Complex.exp_ne_zero]
  ring

#print axioms F_eq_spectral
#print axioms spectral_sum_actual
#print axioms Bpoly_degree
#print axioms Bpoly_eval
end
end OracleClearedColumns


