module
public import Solution.ClearedColumns

@[expose] public section

namespace OracleClearedColumns
open MvPolynomial Matrix OraclePairPolynomial OraclePolynomialCutoff OracleAffineDegree
open scoped BigOperators
noncomputable section

theorem polynomial_path_analytic {σ : Type*} (p : MvPolynomial σ ℂ)
    (g : σ → ℂ → ℂ) (u : ℂ) (hg : ∀ i, AnalyticAt ℂ (g i) u) :
    AnalyticAt ℂ (fun x => aeval (fun i => g i x) p) u := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => c) u)
  | add p q hp hq => simp only [map_add]; exact hp.fun_add hq
  | mul_X p i hp => simp only [map_mul,MvPolynomial.aeval_X]; exact hp.fun_mul (hg i)

theorem F_analytic {n : ℕ} (m : PencilPair n) (z w : ℂ → ℂ) (u : ℂ)
    (hz : AnalyticAt ℂ z u) (hw : AnalyticAt ℂ w u)
    (hL : eval (point3 u (z u) (w u)) (L m) ≠ 0) :
    AnalyticAt ℂ (fun x => F m x (z x) (w x)) u := by
  have hg (i : Fin 3) : AnalyticAt ℂ (paths z w i) u := by
    fin_cases i
    · exact analyticAt_id
    · exact hz
    · exact hw
  have hC := polynomial_path_analytic (N m) (paths z w) u hg
  have hD := polynomial_path_analytic (L m) (paths z w) u hg
  have he : AnalyticAt ℂ (fun x => Complex.exp (z x+w x)) u := by
    rw [show (fun x => Complex.exp (z x+w x)) = fun x => NormedSpace.exp (z x+w x) by funext x; rw [Complex.exp_eq_exp_ℂ]]
    exact AnalyticAt.comp (g := NormedSpace.exp) (f := fun x => z x+w x)
      (NormedSpace.exp_analytic (𝕂 := ℂ) _) (hz.fun_add hw)
  exact ((he.fun_mul hC).fun_div hD hL)

def jetValue {n : ℕ} (m : PencilPair n) (k : ℕ) (u z w : ℂ) : ℂ :=
  Complex.exp (z+w) * eval (point3 u z w) (numeratorIterate (W m) (L m) (E m) (N m) k) /
    (eval (point3 u z w) (L m))^(2*k+1)

theorem jetValue_actual {n : ℕ} (m : PencilPair n)
    (z w : ℂ → ℂ) (s : Set ℂ) (hs : IsOpen s)
    (hz : ∀ u ∈ s, DifferentiableAt ℂ z u) (hw : ∀ u ∈ s, DifferentiableAt ℂ w u)
    (hP : ∀ u ∈ s, (m.A+u • m.B).charpoly.IsRoot (z u))
    (hQ : ∀ u ∈ s, (m.C+u • m.D).charpoly.IsRoot (w u))
    (hL : ∀ u ∈ s, eval (point3 u (z u) (w u)) (L m) ≠ 0)
    (k : ℕ) (u : ℂ) (hu : u ∈ s) :
    iteratedDeriv k (fun x => F m x (z x) (w x)) u = jetValue m k u (z u) (w u) := by
  have h1 (x : ℂ) (hx : x ∈ s) :
      eval (point3 x (z x) (w x)) (lift1 (P m)) = 0 := by
    rw [lift1_eval,P,affine_det_eval,Matrix.smul_one_eq_diagonal,← Matrix.scalar_apply,← Matrix.eval_charpoly]
    exact hP x hx
  have h2 (x : ℂ) (hx : x ∈ s) :
      eval (point3 x (z x) (w x)) (lift2 (Q m)) = 0 := by
    rw [lift2_eval,Q,affine_det_eval,Matrix.smul_one_eq_diagonal,← Matrix.scalar_apply,← Matrix.eval_charpoly]
    exact hQ x hx
  exact pair_cleared_jets (P m) (Q m) (N m) z w s hs hz hw h1 h2 hL k u hu

def scale {n : ℕ} (m : PencilPair n) (r : ℕ) (u z w : ℂ) : ℂ :=
  (eval (point3 u z w) (L m))^(2*r-1) / Complex.exp (z+w)

theorem scale_nonzero {n : ℕ} (m : PencilPair n) (r : ℕ) (u z w : ℂ)
    (hL : eval (point3 u z w) (L m) ≠ 0) : scale m r u z w ≠ 0 :=
  div_ne_zero (pow_ne_zero _ hL) (Complex.exp_ne_zero _)

theorem Bpoly_eval_point {n : ℕ} (m : PencilPair n) (r : ℕ) (k : Fin r) (u z w : ℂ)
    (hL : eval (point3 u z w) (L m) ≠ 0) :
    eval (point3 u z w) (Bpoly m r k) = jetValue m k.val u z w * scale m r u z w := by
  unfold Bpoly jetValue scale
  simp only [map_mul,map_pow]
  rw [show 2*r-1 = 2*k.val+1+2*(r-1-k.val) by omega,pow_add]
  field_simp [hL,Complex.exp_ne_zero]
  ring

#print axioms polynomial_path_analytic
#print axioms F_analytic
#print axioms jetValue_actual
#print axioms scale_nonzero
#print axioms Bpoly_eval_point
end
end OracleClearedColumns

