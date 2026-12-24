module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section

open scoped BigOperators Topology
open Matrix Filter

namespace OracleCoefficientBound
noncomputable section

variable {r c : Type*} [Fintype r] [DecidableEq r] [Fintype c]

def basis (A : Matrix r c ℂ) (e : r → c) : Matrix r r ℂ :=
  A.submatrix id e

def ratio (A : Matrix r c ℂ) (v : r → ℂ) (e : r → c) (j : r) : ℂ :=
  ((basis A e).updateCol j v).det / (basis A e).det

/-- Singular basis ratios are zero (division by zero in the field), harmless. -/
def values (A : Matrix r c ℂ) (v : r → ℂ) : Set ℝ :=
  Set.range (fun t : (r → c) × r => ‖ratio A v t.1 t.2‖⁻¹)

omit [DecidableEq r] [Fintype c] in
theorem basis_mul (U : Matrix r r ℂ) (A : Matrix r c ℂ) (e : r → c) :
    basis (U * A) e = U * basis A e := by
  ext i j
  simp [basis, Matrix.mul_apply, Matrix.submatrix]

omit [Fintype c] in
theorem ratio_gauge (U : Matrix r r ℂ) (A : Matrix r c ℂ) (v : r → ℂ)
    (e : r → c) (j : r) (hU : U.det ≠ 0) :
    ratio (U * A) (U.mulVec v) e j = ratio A v e j := by
  unfold ratio
  rw [basis_mul, ← Matrix.mul_updateCol, Matrix.det_mul, Matrix.det_mul]
  exact mul_div_mul_left _ _ hU

omit [Fintype c] in
theorem values_gauge (U : Matrix r r ℂ) (A : Matrix r c ℂ) (v : r → ℂ)
    (hU : U.det ≠ 0) :
    values (U * A) (U.mulVec v) = values A v := by
  unfold values
  simp_rw [ratio_gauge U A v _ _ hU]

omit [Fintype c] in
theorem values_permute (A : Matrix r c ℂ) (v : r → ℂ) (π : c ≃ c) :
    values (A.submatrix id π) v = values A v := by
  have h (e : r → c) (j : r) :
      ratio (A.submatrix id π) v e j = ratio A v (π ∘ e) j := rfl
  ext z
  constructor
  · rintro ⟨⟨e,j⟩,hz⟩
    exact ⟨(π ∘ e,j),by simpa only [h] using hz⟩
  · rintro ⟨⟨e,j⟩,hz⟩
    refine ⟨(π.symm ∘ e,j),?_⟩
    simp only [h]
    have he : π ∘ (π.symm ∘ e) = e := by funext i; simp
    simpa only [he] using hz

theorem values_finite (A : Matrix r c ℂ) (v : r → ℂ) : (values A v).Finite := by
  classical
  exact Set.finite_range _

theorem uniform_values {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X]
    (A : X → Matrix r c ℂ) (v : X → (r → ℂ))
    (hlocal : ∀ x, ∀ᶠ y in 𝓝 x, ∃ (U : Matrix r r ℂ) (π : c ≃ c),
      U.det ≠ 0 ∧ A y = U * (A x).submatrix id π ∧ v y = U.mulVec (v x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x e j, ‖ratio (A x) (v x) e j‖⁻¹ ≤ C := by
  classical
  let F : X → Set ℝ := fun x => values (A x) (v x)
  have hF : IsLocallyConstant F := (IsLocallyConstant.iff_eventually_eq F).mpr (fun x =>
    (hlocal x).mono (fun y hy => by
      obtain ⟨U,π,hU,hA,hv⟩ := hy
      change values (A y) (v y) = values (A x) (v x)
      rw [hA,hv,values_gauge _ _ _ hU,values_permute]))
  let x0 : X := Classical.choice inferInstance
  obtain ⟨C,hC⟩ := (values_finite (A x0) (v x0)).bddAbove
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x e j
  have hmem : ‖ratio (A x) (v x) e j‖⁻¹ ∈ F x := ⟨(e,j),rfl⟩
  rw [hF.apply_eq_of_preconnectedSpace x x0] at hmem
  exact (hC hmem).trans (le_max_left _ _)

theorem uniform_replacement {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X]
    (A : X → Matrix r c ℂ) (v : X → (r → ℂ))
    (hlocal : ∀ x, ∀ᶠ y in 𝓝 x, ∃ (U : Matrix r r ℂ) (π : c ≃ c),
      U.det ≠ 0 ∧ A y = U * (A x).submatrix id π ∧ v y = U.mulVec (v x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x e j, ratio (A x) (v x) e j ≠ 0 →
       ‖(basis (A x) e).det‖ ≤ C * ‖((basis (A x) e).updateCol j (v x)).det‖ := by
  obtain ⟨C,hC,hbound⟩ := uniform_values A v hlocal
  refine ⟨C,hC,?_⟩
  intro x e j hn
  have hn' : ((basis (A x) e).updateCol j (v x)).det ≠ 0 :=
    fun hz => hn (by simp [ratio,hz])
  have hb := hbound x e j
  simp only [ratio, norm_div, inv_div] at hb
  exact (div_le_iff₀ (norm_pos_iff.mpr hn')).mp hb

end
end OracleCoefficientBound

#print axioms OracleCoefficientBound.ratio_gauge
#print axioms OracleCoefficientBound.values_permute
#print axioms OracleCoefficientBound.uniform_values
#print axioms OracleCoefficientBound.uniform_replacement
