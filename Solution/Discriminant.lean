module
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public section

namespace OracleDiscriminant
open Polynomial Matrix
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Literal characteristic polynomial of the affine pencil with polynomial coefficients. -/
def pencil (A B : Matrix ι ι ℂ) : (Polynomial ℂ)[X] :=
  (A.map (C : ℂ → ℂ[X]) + (X : ℂ[X]) • B.map (C : ℂ → ℂ[X])).charpoly

def discriminant (A B : Matrix ι ι ℂ) : ℂ[X] :=
  (pencil A B).resultant (pencil A B).derivative
    (Fintype.card ι) (Fintype.card ι - 1)

theorem specialize_pencil (A B : Matrix ι ι ℂ) (u : ℂ) :
    (pencil A B).map (evalRingHom u) = (A + u • B).charpoly := by
  rw [pencil, ← Matrix.charpoly_map]
  congr 1
  ext i j
  simp [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact mul_comm _ _

theorem specialize_discriminant (A B : Matrix ι ι ℂ) (u : ℂ) :
    (discriminant A B).eval u =
      (A + u • B).charpoly.resultant (A + u • B).charpoly.derivative := by
  have hspec := specialize_pencil A B u
  have hdeg : (A + u • B).charpoly.natDegree = Fintype.card ι :=
    Matrix.charpoly_natDegree_eq_dim _
  have hddeg : (A + u • B).charpoly.derivative.natDegree = Fintype.card ι - 1 := by
    rw [Polynomial.natDegree_derivative, hdeg]
  unfold discriminant
  change (evalRingHom u) ((pencil A B).resultant (pencil A B).derivative
    (Fintype.card ι) (Fintype.card ι - 1)) = _
  rw [← Polynomial.resultant_map_map _ _ _ _ (evalRingHom u)]
  rw [← Polynomial.derivative_map, hspec]
  simp only [hdeg, hddeg]

theorem nonzero_of_separable (A B : Matrix ι ι ℂ) (u : ℂ)
    (hu : (A + u • B).charpoly.Separable) : discriminant A B ≠ 0 := by
  intro h
  have he : (A + u • B).charpoly.resultant (A + u • B).charpoly.derivative = 0 := by
    rw [← specialize_discriminant, h, eval_zero]
  exact ((Polynomial.resultant_eq_zero_iff.mp he).2)
    ((Polynomial.separable_def _).mp hu)

theorem separable_of_eval_nonzero (A B : Matrix ι ι ℂ) (u : ℂ)
    (hu : (discriminant A B).eval u ≠ 0) : (A + u • B).charpoly.Separable := by
  rw [Polynomial.separable_def]
  by_contra hc
  apply hu
  rw [specialize_discriminant]
  exact Polynomial.resultant_eq_zero_iff.mpr
    ⟨Or.inl (Matrix.charpoly_monic _).ne_zero, hc⟩

theorem separable_of_distinct_roots (M : Matrix ι ι ℂ) (z : ι → ℂ)
    (hz : Function.Injective z) (hr : ∀ i, M.charpoly.IsRoot (z i)) :
    M.charpoly.Separable := by
  classical
  let p := M.charpoly
  have hp : p ≠ 0 := M.charpoly_monic.ne_zero
  have hsp := IsAlgClosed.splits p
  apply (Polynomial.nodup_roots_iff_of_splits hp hsp).mp
  have hmem (i : ι) : z i ∈ p.roots.toFinset := by
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hr i))
  let f : ι → ↥p.roots.toFinset := fun i => ⟨z i, hmem i⟩
  have hfi : Function.Injective f := fun i j hij => hz (congrArg Subtype.val hij)
  have hcard := Fintype.card_le_of_injective f hfi
  have hroots : p.roots.card = Fintype.card ι := by
    rw [← hsp.natDegree_eq_card_roots]
    exact M.charpoly_natDegree_eq_dim
  have hle : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
  have heq : p.roots.toFinset.card = p.roots.card := by
    apply le_antisymm hle
    rw [hroots]
    simpa using hcard
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp heq

theorem distinct_roots_of_separable (M : Matrix ι ι ℂ) (h : M.charpoly.Separable) :
    ∃ z : ι → ℂ, Function.Injective z ∧
      (∀ i, M.charpoly.IsRoot (z i)) ∧
      ∀ i, M.charpoly.derivative.eval (z i) ≠ 0 := by
  classical
  let p := M.charpoly
  have hsp := IsAlgClosed.splits p
  have hcard : p.roots.toFinset.card = Fintype.card ι := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots h),
      ← hsp.natDegree_eq_card_roots]
    exact M.charpoly_natDegree_eq_dim
  let e : ι ≃ ↥p.roots.toFinset :=
    (Fintype.equivFin ι).trans (Finset.equivFinOfCardEq hcard).symm
  let z : ι → ℂ := fun i => (e i).val
  have hz : Function.Injective z := fun i j hij => e.injective (Subtype.ext hij)
  have hr : ∀ i, p.IsRoot (z i) := fun i =>
    (Polynomial.mem_roots M.charpoly_monic.ne_zero).mp
      (Multiset.mem_toFinset.mp (e i).property)
  refine ⟨z, hz, hr, ?_⟩
  intro i
  have hhroot : Polynomial.aeval (z i) p = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.IsRoot] using hr i
  have hn := Polynomial.Separable.aeval_derivative_ne_zero h hhroot
  simpa [Polynomial.aeval_def] using hn

theorem affine_regular_except_polynomial (A B : Matrix ι ι ℂ) (u₀ : ℂ)
    (z₀ : ι → ℂ) (hz₀ : Function.Injective z₀)
    (hr₀ : ∀ i, (A + u₀ • B).charpoly.IsRoot (z₀ i)) :
    ∃ D : ℂ[X], D ≠ 0 ∧ ∀ u, D.eval u ≠ 0 →
      ∃ z : ι → ℂ, Function.Injective z ∧
      (∀ i, (A + u • B).charpoly.IsRoot (z i)) ∧
      ∀ i, (A + u • B).charpoly.derivative.eval (z i) ≠ 0 := by
  refine ⟨discriminant A B, nonzero_of_separable A B u₀
    (separable_of_distinct_roots _ z₀ hz₀ hr₀), ?_⟩
  intro u hu
  exact distinct_roots_of_separable _ (separable_of_eval_nonzero A B u hu)

#print axioms specialize_pencil
#print axioms specialize_discriminant
#print axioms nonzero_of_separable
#print axioms separable_of_eval_nonzero
#print axioms separable_of_distinct_roots
#print axioms distinct_roots_of_separable
#print axioms affine_regular_except_polynomial
end
end OracleDiscriminant
