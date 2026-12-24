module
public import Solution.ActualMinorPoly
public import Solution.RealColumns
public import Solution.RootInfinity
public import Solution.Discriminant

@[expose] public section

namespace OraclePencilRegularity
open OracleClearedColumns OracleActualMinorPolynomials OracleDiscriminant OracleRealRootBranch
open Matrix Polynomial Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 0

def RealDiagonalPencils {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) : Prop :=
  ∀ b, ∃ A C : Matrix (Fin (n b+1)) (Fin (n b+1)) ℝ,
    ∃ dB dD : Fin (n b+1) → ℝ,
      (m b).A = A.map Complex.ofReal ∧ (m b).C = C.map Complex.ofReal ∧
      (m b).B = (Matrix.diagonal dB).map Complex.ofReal ∧
      (m b).D = (Matrix.diagonal dD).map Complex.ofReal ∧
      Function.Injective dB ∧ Function.Injective dD

theorem real_root_to_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (d : ι → ℝ) (x z : ℝ)
    (hz : (A + x • Matrix.diagonal d).charpoly.IsRoot z) :
    (A.map Complex.ofReal + (x:ℂ) • (Matrix.diagonal d).map Complex.ofReal).charpoly.IsRoot (z:ℂ) := by
  change _ = 0 at hz ⊢
  rw [Matrix.eval_charpoly] at hz ⊢
  have he : Matrix.scalar ι (z:ℂ) - (A.map Complex.ofReal + (x:ℂ) • (Matrix.diagonal d).map Complex.ofReal) =
      (Matrix.scalar ι z - (A + x • Matrix.diagonal d)).map Complex.ofReal := by
    ext i j
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul]
    rw [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
    by_cases h : i=j
    · subst j
      simp
    · simp [Matrix.scalar, Matrix.diagonal,h]
  rw [he]
  change (Complex.ofRealHom.mapMatrix (Matrix.scalar ι z - (A + x • Matrix.diagonal d))).det = 0
  rw [← Complex.ofRealHom.map_det,hz]
  simp

theorem eventual_real_full_roots {n : Bool → ℕ} (m : ∀ b, PencilPair (n b))
    (hm : RealDiagonalPencils m) :
    ∀ᶠ x : ℝ in atTop, ∃ z w : ∀ b, Fin (n b+1) → ℂ,
      (∀ b, Function.Injective (z b)) ∧ (∀ b, Function.Injective (w b)) ∧
      (∀ b i, ((m b).A+(x:ℂ) • (m b).B).charpoly.IsRoot (z b i)) ∧
      (∀ b i, ((m b).C+(x:ℂ) • (m b).D).charpoly.IsRoot (w b i)) ∧
      (∀ b i, (z b i).im = 0) ∧ (∀ b i, (w b i).im = 0) := by
  classical
  choose A C dB dD hA hC hB hD hB' hD' using hm
  have hL : ∀ b, ∀ᶠ x : ℝ in atTop, ∃ z : Fin (n b+1) → ℝ, Function.Injective z ∧
      ∀ i, (A b+x • Matrix.diagonal (dB b)).charpoly.IsRoot (z i) := fun b => real_roots_at_infinity (A b) (dB b) (hB' b)
  have hR : ∀ b, ∀ᶠ x : ℝ in atTop, ∃ w : Fin (n b+1) → ℝ, Function.Injective w ∧
      ∀ i, (C b+x • Matrix.diagonal (dD b)).charpoly.IsRoot (w i) := fun b => real_roots_at_infinity (C b) (dD b) (hD' b)
  filter_upwards [Filter.eventually_all.mpr hL,Filter.eventually_all.mpr hR] with x hx hy
  choose z hz hzr using hx
  choose w hw hwr using hy
  refine ⟨fun b i => (z b i:ℂ),fun b i => (w b i:ℂ),?_,?_,?_,?_,?_,?_⟩
  · intro b i j hij
    exact hz b (Complex.ofReal_injective hij)
  · intro b i j hij
    exact hw b (Complex.ofReal_injective hij)
  · intro b i
    rw [hA b,hB b]
    exact real_root_to_complex (A b) (dB b) x (z b i) (hzr b i)
  · intro b i
    rw [hC b,hD b]
    exact real_root_to_complex (C b) (dD b) x (w b i) (hwr b i)
  · simp
  · simp

theorem eventual_real_minor_roots {n : Bool → ℕ} (m : ∀ b, PencilPair (n b))
    (hm : RealDiagonalPencils m) (r : ℕ)
    (hreal : ∀ (x : ℝ) (z w : ∀ b, Fin (n b+1) → ℂ),
      (∀ b i, (z b i).im = 0) → (∀ b i, (w b i).im = 0) →
      ∀ e : Fin r → Terms n, ((numericMatrix m (x:ℂ) z w e).det).im = 0) :
    ∀ᶠ x : ℝ in atTop, ∃ z w : ∀ b, Fin (n b+1) → ℂ,
      (∀ b, Function.Injective (z b)) ∧ (∀ b, Function.Injective (w b)) ∧
      (∀ b i, ((m b).A+(x:ℂ) • (m b).B).charpoly.IsRoot (z b i)) ∧
      (∀ b i, ((m b).C+(x:ℂ) • (m b).D).charpoly.IsRoot (w b i)) ∧
      (∀ e : Fin r → Terms n, ((numericMatrix m (x:ℂ) z w e).det).im = 0) := by
  filter_upwards [eventual_real_full_roots m hm] with x hx
  obtain ⟨z,w,hz,hw,h1,h2,hrz,hrw⟩ := hx
  exact ⟨z,w,hz,hw,h1,h2,hreal x z w hrz hrw⟩

def allDisc {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) : ℂ[X] :=
  ∏ b : Bool, (discriminant (m b).A (m b).B * discriminant (m b).C (m b).D)

theorem allDisc_nonzero {n : Bool → ℕ} (m : ∀ b, PencilPair (n b))
    (hm : RealDiagonalPencils m) : allDisc m ≠ 0 := by
  obtain ⟨x,z,w,hz,hw,h1,h2,hrz,hrw⟩ := (eventual_real_full_roots m hm).exists
  unfold allDisc
  apply Finset.prod_ne_zero_iff.mpr
  intro b _
  exact mul_ne_zero (nonzero_of_separable _ _ (x:ℂ) (separable_of_distinct_roots _ (z b) (hz b) (h1 b)))
    (nonzero_of_separable _ _ (x:ℂ) (separable_of_distinct_roots _ (w b) (hw b) (h2 b)))

theorem allDisc_regular {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) (u : ℂ)
    (hu : (allDisc m).eval u ≠ 0) :
    ∃ z w : ∀ b, Fin (n b+1) → ℂ,
      (∀ b, Function.Injective (z b)) ∧ (∀ b, Function.Injective (w b)) ∧
      (∀ b i, ((m b).A+u • (m b).B).charpoly.IsRoot (z b i)) ∧
      (∀ b i, ((m b).C+u • (m b).D).charpoly.IsRoot (w b i)) ∧
      (∀ b i, ((m b).A+u • (m b).B).charpoly.derivative.eval (z b i) ≠ 0) ∧
      (∀ b i, ((m b).C+u • (m b).D).charpoly.derivative.eval (w b i) ≠ 0) := by
  classical
  unfold allDisc at hu
  rw [Polynomial.eval_prod] at hu
  simp only [Polynomial.eval_mul,Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies,mul_ne_zero_iff] at hu
  have h1 (b : Bool) := distinct_roots_of_separable ((m b).A+u • (m b).B)
    (separable_of_eval_nonzero _ _ _ (hu b).1)
  have h2 (b : Bool) := distinct_roots_of_separable ((m b).C+u • (m b).D)
    (separable_of_eval_nonzero _ _ _ (hu b).2)
  choose z hz hzr hzd using h1
  choose w hw hwr hwd using h2
  exact ⟨z,w,hz,hw,hzr,hwr,hzd,hwd⟩


theorem realData_of_diagonal {n : Bool → ℕ} (m : ∀ b, PencilPair (n b))
    (hm : RealDiagonalPencils m) (ha : ∀ b i, (m b).α i = star ((m b).α i)) :
    ∀ b, RealData (m b) := by
  intro b
  obtain ⟨A,C,dB,dD,hA,hC,hB,hD,hBi,hDi⟩ := hm b
  refine ⟨fun i => (ha b i).symm,?_,?_,?_,?_⟩
  · rw [hA]
    simp
  · rw [hB]
    simp
  · rw [hC]
    simp
  · rw [hD]
    simp

theorem actual_eventual_real_minor_roots {n : Bool → ℕ} (m : ∀ b, PencilPair (n b))
    (hm : RealDiagonalPencils m) (hreal : ∀ b, RealData (m b)) (r : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∃ z w : ∀ b, Fin (n b+1) → ℂ,
      (∀ b, Function.Injective (z b)) ∧ (∀ b, Function.Injective (w b)) ∧
      (∀ b i, ((m b).A+(x:ℂ) • (m b).B).charpoly.IsRoot (z b i)) ∧
      (∀ b i, ((m b).C+(x:ℂ) • (m b).D).charpoly.IsRoot (w b i)) ∧
      (∀ e : Fin r → Terms n, ((numericMatrix m (x:ℂ) z w e).det).im = 0) := by
  apply eventual_real_minor_roots m hm r
  intro x z w hz hw e
  have hz' : (fun b i => ((z b i).re : ℂ)) = z := by
    funext b i
    apply Complex.ext <;> simp [hz]
  have hw' : (fun b i => ((w b i).re : ℂ)) = w := by
    funext b i
    apply Complex.ext <;> simp [hw]
  have h := numericDet_real m hreal r x (fun b i => (z b i).re) (fun b i => (w b i).re) e
  simpa only [hz',hw'] using h

#print axioms realData_of_diagonal
#print axioms actual_eventual_real_minor_roots

#print axioms real_root_to_complex
#print axioms eventual_real_full_roots
#print axioms eventual_real_minor_roots
#print axioms allDisc_nonzero
#print axioms allDisc_regular
end
end OraclePencilRegularity
