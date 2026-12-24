module
public import Solution.ClearedColumns
public import Solution.ActualMinorPoly

@[expose] public section

namespace OracleClearedColumns
open MvPolynomial Matrix OraclePairPolynomial OraclePolynomialCutoff OracleAffineDegree
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000

def realPoly {σ : Type*} (p : MvPolynomial σ ℂ) : Prop := MvPolynomial.map (starRingEnd ℂ) p = p

theorem realPoly_eval {σ : Type*} {p : MvPolynomial σ ℂ} (hp : realPoly p)
    (x : σ → ℂ) (hx : ∀ i, star (x i) = x i) : star (eval x p) = eval x p := by
  have h := MvPolynomial.hom_eval₂ p (RingHom.id ℂ) (starRingEnd ℂ) x
  change star (eval x p) = _ at h
  rw [show (starRingEnd ℂ).comp (RingHom.id ℂ) = starRingEnd ℂ by rfl] at h
  simp_rw [starRingEnd_apply,hx] at h
  have hh := eval₂_map (starRingEnd ℂ) x (RingHom.id ℂ) p
  change eval x (MvPolynomial.map (starRingEnd ℂ) p) = eval₂ (starRingEnd ℂ) x p at hh
  rw [show MvPolynomial.map (starRingEnd ℂ) p = p from hp] at hh
  exact h.trans hh.symm

theorem realPoly_C {σ : Type*} (c : ℂ) (h : star c = c) : realPoly (MvPolynomial.C c : MvPolynomial σ ℂ) := by
  unfold realPoly
  rw [MvPolynomial.map_C]
  exact congrArg MvPolynomial.C h
theorem realPoly_X {σ : Type*} (i : σ) : realPoly (MvPolynomial.X i : MvPolynomial σ ℂ) := by
  simp [realPoly]
theorem realPoly_add {σ : Type*} {p q : MvPolynomial σ ℂ} (hp : realPoly p) (hq : realPoly q) : realPoly (p+q) := by
  unfold realPoly at *; rw [map_add,hp,hq]
theorem realPoly_mul {σ : Type*} {p q : MvPolynomial σ ℂ} (hp : realPoly p) (hq : realPoly q) : realPoly (p*q) := by
  unfold realPoly at *; rw [map_mul,hp,hq]
theorem realPoly_neg {σ : Type*} {p : MvPolynomial σ ℂ} (hp : realPoly p) : realPoly (-p) := by
  unfold realPoly at *; rw [map_neg,hp]
theorem realPoly_pow {σ : Type*} {p : MvPolynomial σ ℂ} (hp : realPoly p) (k : ℕ) : realPoly (p^k) := by
  unfold realPoly at *; rw [map_pow,hp]
theorem realPoly_pderiv {σ : Type*} {p : MvPolynomial σ ℂ} (hp : realPoly p) (i : σ) : realPoly (pderiv i p) := by
  unfold realPoly at *; rw [← pderiv_map,hp]
theorem realPoly_sum {σ ι : Type*} [Fintype ι] (p : ι → MvPolynomial σ ℂ) (hp : ∀ i, realPoly (p i)) :
    realPoly (∑ i,p i) := by
  unfold realPoly at *
  rw [map_sum]
  simp_rw [hp]
theorem realPoly_rename {σ τ : Type*} {p : MvPolynomial σ ℂ} (hp : realPoly p) (f : σ → τ) :
    realPoly (rename f p) := by
  unfold realPoly at *; rw [map_rename,hp]

theorem realPoly_pencil {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : ∀ i j, star (A i j)=A i j) (hB : ∀ i j, star (B i j)=B i j)
    (i j : ι) : realPoly (affinePencil A B i j) := by
  unfold affinePencil affineEntry
  apply realPoly_add
  · apply realPoly_add
    · apply realPoly_C
      simp [hA]
    · apply realPoly_mul (realPoly_C _ _) (realPoly_X _)
      split_ifs <;> simp
  · exact realPoly_mul (realPoly_C _ (by simp [hB])) (realPoly_X _)

theorem realPoly_det {σ ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (MvPolynomial σ ℂ)) (hA : ∀ i j, realPoly (A i j)) :
    realPoly A.det := by
  unfold realPoly
  rw [RingHom.map_det]
  congr
  apply Matrix.ext
  intro i j
  exact hA i j

theorem realPoly_adjugate {σ ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (MvPolynomial σ ℂ)) (hA : ∀ i j, realPoly (A i j)) (i j : ι) :
    realPoly (A.adjugate i j) := by
  unfold realPoly
  have h : A.map (MvPolynomial.map (starRingEnd ℂ)) = A := by
    apply Matrix.ext
    intro i j
    exact hA i j
  have he := congrArg (fun M : Matrix ι ι (MvPolynomial σ ℂ) => M i j) ((MvPolynomial.map (starRingEnd ℂ)).map_adjugate A)
  change MvPolynomial.map (starRingEnd ℂ) (A.adjugate i j) = (A.map (MvPolynomial.map (starRingEnd ℂ))).adjugate i j at he
  rw [h] at he
  exact he

def RealData {n : ℕ} (m : PencilPair n) : Prop :=
  (∀ i, star (m.α i)=m.α i) ∧ (∀ i j, star (m.A i j)=m.A i j) ∧
  (∀ i j, star (m.B i j)=m.B i j) ∧ (∀ i j, star (m.C i j)=m.C i j) ∧ (∀ i j, star (m.D i j)=m.D i j)

theorem realPoly_pair {n : ℕ} (m : PencilPair n) (hm : RealData m) :
    realPoly (L m) ∧ (∀ i, realPoly (W m i)) ∧ realPoly (E m) ∧ realPoly (N m) := by
  obtain ⟨ha,hA,hB,hC,hD⟩ := hm
  have hp : realPoly (P m) := realPoly_det _ (realPoly_pencil _ _ hA hB)
  have hq : realPoly (Q m) := realPoly_det _ (realPoly_pencil _ _ hC hD)
  have h1 (i : Fin 2) : realPoly (lift1 (pderiv i (P m))) := realPoly_rename (realPoly_pderiv hp i) _
  have h2 (i : Fin 2) : realPoly (lift2 (pderiv i (Q m))) := realPoly_rename (realPoly_pderiv hq i) _
  have hl : realPoly (L m) := realPoly_mul (h1 0) (h2 0)
  have hw (i : Fin 3) : realPoly (W m i) := by
    fin_cases i
    · exact hl
    · exact realPoly_neg (realPoly_mul (h1 1) (h2 0))
    · exact realPoly_neg (realPoly_mul (h1 0) (h2 1))
  refine ⟨hl,hw,realPoly_add (hw 1) (hw 2),?_⟩
  unfold N pairNumerator
  apply realPoly_sum
  intro i
  apply realPoly_sum
  intro j
  apply realPoly_sum
  intro k
  exact realPoly_mul (realPoly_mul (realPoly_C _ (ha i))
    (realPoly_rename (realPoly_adjugate _ (realPoly_pencil _ _ hA hB) i k) _))
    (realPoly_rename (realPoly_adjugate _ (realPoly_pencil _ _ hC hD) k j) _)

theorem realPoly_weightedDeriv {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℂ}
    (Q : σ → MvPolynomial σ ℂ) (hp : realPoly p) (hQ : ∀ i, realPoly (Q i)) :
    realPoly (weightedDeriv Q p) :=
  realPoly_sum _ (fun i => realPoly_mul (hQ i) (realPoly_pderiv hp i))

theorem realPoly_numerator {σ : Type*} [Fintype σ] (Q : σ → MvPolynomial σ ℂ)
    (L E C : MvPolynomial σ ℂ) (hQ : ∀ i, realPoly (Q i)) (hL : realPoly L) (hE : realPoly E) (hC : realPoly C)
    (k : ℕ) : realPoly (numeratorIterate Q L E C k) := by
  induction k with
  | zero => exact hC
  | succ k ih =>
    unfold numeratorIterate numeratorStep
    have h1 := realPoly_mul hL (realPoly_weightedDeriv Q ih hQ)
    have h2 := realPoly_mul (realPoly_weightedDeriv Q hL hQ) ih
    have h3 := realPoly_mul (realPoly_mul hL hE) ih
    have hh : realPoly (((2*k+1 : ℕ) : ℂ) • (weightedDeriv Q L * numeratorIterate Q L E C k)) := by
      rw [Algebra.smul_def]
      exact realPoly_mul (realPoly_C _ (by simp)) h2
    rw [sub_eq_add_neg]
    exact realPoly_add (realPoly_add h1 (realPoly_neg hh)) h3

theorem Bpoly_real {n : ℕ} (m : PencilPair n) (hm : RealData m) (r : ℕ) (k : Fin r)
    (u z w : ℝ) : star (eval (point3 (u:ℂ) (z:ℂ) (w:ℂ)) (Bpoly m r k)) =
      eval (point3 (u:ℂ) (z:ℂ) (w:ℂ)) (Bpoly m r k) := by
  obtain ⟨hL,hW,hE,hN⟩ := realPoly_pair m hm
  apply realPoly_eval
  · unfold Bpoly
    exact realPoly_mul (realPoly_numerator _ _ _ _ hW hL hE hN _) (realPoly_pow hL _)
  · intro i
    fin_cases i <;> simp [point3]

#print axioms realPoly_eval
#print axioms realPoly_pair
#print axioms realPoly_numerator
#print axioms Bpoly_real
end
end OracleClearedColumns

namespace OracleActualMinorPolynomials
open OracleClearedColumns
open scoped BigOperators
noncomputable section

theorem numericDet_real {n : Bool → ℕ} (m : ∀ b, PencilPair (n b))
    (hm : ∀ b, RealData (m b)) (r : ℕ) (u : ℝ)
    (z w : ∀ b, Fin (n b+1) → ℝ) (e : Fin r → Terms n) :
    (numericMatrix m (u:ℂ) (fun b i => (z b i:ℂ)) (fun b i => (w b i:ℂ)) e).det.im = 0 := by
  let M := numericMatrix m (u:ℂ) (fun b i => (z b i:ℂ)) (fun b i => (w b i:ℂ)) e
  have hstar : M.map (starRingEnd ℂ) = M := by
    apply Matrix.ext
    intro i j
    exact Bpoly_real (m (e j).1) (hm _) r i u (z (e j).1 (e j).2.1) (w (e j).1 (e j).2.2)
  change M.det.im = 0
  apply Complex.conj_eq_iff_im.mp
  rw [RingHom.map_det]
  change (M.map (starRingEnd ℂ)).det = M.det
  rw [hstar]

#print axioms numericDet_real
end
end OracleActualMinorPolynomials
