module
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Matrix.Normed
import all Mathlib.Analysis.Calculus.Implicit
import all Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

@[expose] public section

open Filter
open scoped Topology
namespace OracleRootBranch

theorem analytic_implicit_branch (f : ℂ × ℂ → ℂ) (a b : ℂ)
    (hf : AnalyticAt ℂ f (a,b))
    (hderiv : ((fderiv ℂ f (a,b)) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible) :
    ∃ g : ℂ → ℂ, g a = b ∧ AnalyticAt ℂ g a ∧
      (∀ᶠ x in 𝓝 a, f (x,g x) = f (a,b)) := by
  let K := hf.hasStrictFDerivAt
  let φ := K.implicitFunctionDataOfProdDomain hderiv
  let g := K.implicitFunctionOfProdDomain hderiv
  refine ⟨g,?_,?_,K.eventually_apply_implicitFunctionOfProdDomain hderiv⟩
  · exact (K.eventually_apply_eq_iff_implicitFunctionOfProdDomain hderiv).self_of_nhds.mp rfl
  · let e := φ.leftDeriv.equivProdOfSurjectiveOfIsCompl φ.rightDeriv φ.range_leftDeriv
      φ.range_rightDeriv φ.isCompl_ker
    have ha : AnalyticAt ℂ φ.prodFun φ.pt := by
      exact hf.prod ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (a,b))
    have hfd : fderiv ℂ φ.prodFun φ.pt = (e : _ →L[ℂ] _) :=
      φ.hasStrictFDerivAt.hasFDerivAt.fderiv
    have hsymm := φ.toOpenPartialHomeomorph.analyticAt_symm'
      (i := e) φ.pt_mem_toOpenPartialHomeomorph_source ha hfd
    have hc : AnalyticAt ℂ (fun x : ℂ => (f (a,b),x)) a := analyticAt_const.prod analyticAt_id
    change AnalyticAt ℂ φ.toOpenPartialHomeomorph.symm (f (a,b),a) at hsymm
    have hcomp : AnalyticAt ℂ (fun x : ℂ => φ.toOpenPartialHomeomorph.symm (f (a,b),x)) a :=
      AnalyticAt.comp (g := φ.toOpenPartialHomeomorph.symm) (f := fun x : ℂ => (f (a,b),x)) hsymm hc
    exact AnalyticAt.comp (g := (ContinuousLinearMap.snd ℂ ℂ ℂ))
      (f := fun x : ℂ => φ.toOpenPartialHomeomorph.symm (f (a,b),x))
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _) hcomp

#print axioms analytic_implicit_branch
end OracleRootBranch

namespace OracleRootBranch
open Matrix Polynomial
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable section

def charPencil (A B : Matrix ι ι ℂ) (p : ℂ × ℂ) : ℂ :=
  (Matrix.scalar ι p.2 - (A + p.1 • B)).det

theorem charPencil_eval (A B : Matrix ι ι ℂ) (a b : ℂ) :
    charPencil A B (a,b) = (A+a • B).charpoly.eval b := by
  rw [Matrix.eval_charpoly]
  rfl

theorem charPencil_analytic (A B : Matrix ι ι ℂ) (p : ℂ × ℂ) :
    AnalyticAt ℂ (charPencil A B) p := by
  unfold charPencil
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_fun_prod
  intro i _
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.scalar_apply]
  by_cases h : σ i = i
  · simp only [Matrix.diagonal_apply,h,ite_true]
    exact ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt p).sub
      (analyticAt_const.add (((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p).mul analyticAt_const))
  · simp only [Matrix.diagonal_apply,h,ite_false]
    exact analyticAt_const.sub
      (analyticAt_const.add (((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p).mul analyticAt_const))

theorem charPencil_partial (A B : Matrix ι ι ℂ) (a b : ℂ) :
    fderiv ℂ (charPencil A B) (a,b) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ =
      (A+a • B).charpoly.derivative.eval b • ContinuousLinearMap.id ℂ ℂ := by
  have ha := (charPencil_analytic A B (a,b)).hasStrictFDerivAt.hasFDerivAt
  let L : ℂ →L[ℂ] ℂ × ℂ := ContinuousLinearMap.inr ℂ ℂ ℂ
  have hc : HasFDerivAt (fun y : ℂ => (a,y)) L b := by
    exact (hasFDerivAt_const a (x := b)).prodMk (hasFDerivAt_id b)
  have hh := ha.comp b hc
  have he : (fun y : ℂ => charPencil A B (a,y)) = fun y => (A+a • B).charpoly.eval y := by
    funext y
    exact charPencil_eval A B a y
  have hpol := ((A+a • B).charpoly.hasDerivAt b).hasFDerivAt
  rw [← he] at hpol
  have hp : ContinuousLinearMap.toSpanSingleton ℂ ((A+a • B).charpoly.derivative.eval b) =
      (A+a • B).charpoly.derivative.eval b • ContinuousLinearMap.id ℂ ℂ := by
    ext
    simp
  rw [hp] at hpol
  exact hh.unique hpol

theorem characteristic_analytic_root (A B : Matrix ι ι ℂ) (a b : ℂ)
    (hr : (A+a • B).charpoly.IsRoot b)
    (hs : (A+a • B).charpoly.derivative.eval b ≠ 0) :
    ∃ g : ℂ → ℂ, g a = b ∧ AnalyticAt ℂ g a ∧
      ∀ᶠ x in 𝓝 a, (A+x • B).charpoly.IsRoot (g x) := by
  have hinv : ((fderiv ℂ (charPencil A B) (a,b)) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    rw [charPencil_partial]
    let e : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hs)
    have he : (e : ℂ →L[ℂ] ℂ) = (A+a • B).charpoly.derivative.eval b • ContinuousLinearMap.id ℂ ℂ := by
      ext
      simp [e]
    rw [← he]
    exact ContinuousLinearMap.isInvertible_equiv
  obtain ⟨g,hg,hga,he⟩ := analytic_implicit_branch (charPencil A B) a b (charPencil_analytic A B _) hinv
  refine ⟨g,hg,hga,?_⟩
  filter_upwards [he] with x hx
  rwa [charPencil_eval,charPencil_eval,hr] at hx

#print axioms charPencil_eval
#print axioms charPencil_analytic
#print axioms charPencil_partial
#print axioms characteristic_analytic_root
end
end OracleRootBranch


noncomputable section
open scoped BigOperators
open Matrix Polynomial Module.End

namespace OracleSpectral
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem diagonalization_of_distinct_roots (A : Matrix ι ι ℂ) (z : ι → ℂ)
    (hz : Function.Injective z) (hroot : ∀ i, A.charpoly.IsRoot (z i)) :
    ∃ U : (Matrix ι ι ℂ)ˣ, A = (U : Matrix ι ι ℂ) * Matrix.diagonal z * (↑U⁻¹ : Matrix ι ι ℂ) := by
  have he (i : ι) : Module.End.HasEigenvalue (A.toLin') (z i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact hroot i
  choose v hv using fun i => Module.End.HasEigenvalue.exists_hasEigenvector (he i)
  have hi := Module.End.eigenvectors_linearIndependent' (A.toLin') z hz v hv
  let V : Matrix ι ι ℂ := fun i j => v j i
  have hcol : LinearIndependent ℂ V.col := hi
  obtain ⟨U,hU⟩ := Matrix.linearIndependent_col_iff_isUnit.mp hcol
  have hmul : A * V = V * Matrix.diagonal z := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.mul_apply]
    have h := congrFun (Module.End.HasEigenvector.apply_eq_smul (hv j)) i
    rw [Matrix.toLin'_apply, Matrix.mulVec] at h
    change (∑ k, A i k * v j k) = z j * v j i at h
    change (∑ k, A i k * v j k) = v j i * z j
    rw [h,mul_comm]
  have h' : A * (U : Matrix ι ι ℂ) = (U : Matrix ι ι ℂ) * Matrix.diagonal z := by simpa [hU] using hmul
  refine ⟨U,?_⟩
  calc
    A = A * (U : Matrix ι ι ℂ) * (↑U⁻¹ : Matrix ι ι ℂ) := by rw [mul_assoc,Units.mul_inv,mul_one]
    _ = (U : Matrix ι ι ℂ) * Matrix.diagonal z * (↑U⁻¹ : Matrix ι ι ℂ) := by rw [h']

theorem units_adjugate (U : (Matrix ι ι ℂ)ˣ) :
    Matrix.adjugate (U : Matrix ι ι ℂ) = (Matrix.det (U : Matrix ι ι ℂ)) • (↑U⁻¹ : Matrix ι ι ℂ) := by
  calc
    _ = Matrix.adjugate (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) * (↑U⁻¹ : Matrix ι ι ℂ) := by rw [mul_assoc,Units.mul_inv,mul_one]
    _ = _ := by rw [Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]

theorem adjugate_units_conj (U : (Matrix ι ι ℂ)ˣ) (A : Matrix ι ι ℂ) :
    Matrix.adjugate ((U : Matrix ι ι ℂ)*A*(↑U⁻¹ : Matrix ι ι ℂ)) =
      (U : Matrix ι ι ℂ) * Matrix.adjugate A * (↑U⁻¹ : Matrix ι ι ℂ) := by
  rw [Matrix.adjugate_mul_distrib,Matrix.adjugate_mul_distrib,units_adjugate U,units_adjugate U⁻¹]
  simp only [inv_inv]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have hdet : Matrix.det (U : Matrix ι ι ℂ) * Matrix.det (↑U⁻¹ : Matrix ι ι ℂ) = 1 := by
    rw [← Matrix.det_mul,Units.mul_inv,Matrix.det_one]
  rw [← mul_assoc, hdet, one_smul]

def derivativeFactor (z : ι → ℂ) (i : ι) : ℂ :=
  ∏ j ∈ Finset.univ.erase i, (z i-z j)

theorem derivativeFactor_ne_zero (z : ι → ℂ) (hz : Function.Injective z) (i : ι) :
    derivativeFactor z i ≠ 0 := by
  unfold derivativeFactor
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hj).1 (hz he).symm)

theorem charpoly_diagonal_deriv (z : ι → ℂ) (i : ι) :
    (Matrix.charpoly (Matrix.diagonal z)).derivative.eval (z i) = derivativeFactor z i := by
  rw [Matrix.charpoly_diagonal]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => Polynomial.X - Polynomial.C (z j)) (Finset.mem_univ i)]
  rw [Polynomial.derivative_mul]
  simp [derivativeFactor,Polynomial.eval_prod]

theorem diagonal_adjugate_root (z : ι → ℂ) (i : ι) :
    Matrix.adjugate (z i • (1 : Matrix ι ι ℂ)-Matrix.diagonal z) =
      derivativeFactor z i • Matrix.diagonal (fun j => if j = i then (1 : ℂ) else 0) := by
  rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub,Matrix.adjugate_diagonal]
  ext j k
  by_cases h : j = k
  · subst k
    simp only [Matrix.diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul]
    by_cases hj : j = i
    · subst j
      simp [derivativeFactor]
    · rw [show (∏ a ∈ Finset.univ.erase j, (z i - z a)) = 0 by
        apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hj,Finset.mem_univ i⟩)
        simp]
      simp [hj]
  · simp [h]

theorem conjugate_scalar_shift (U : (Matrix ι ι ℂ)ˣ) (D : Matrix ι ι ℂ) (c : ℂ) :
    c • (1 : Matrix ι ι ℂ) - (U : Matrix ι ι ℂ)*D*(↑U⁻¹ : Matrix ι ι ℂ) =
      (U : Matrix ι ι ℂ)*(c • (1 : Matrix ι ι ℂ)-D)*(↑U⁻¹ : Matrix ι ι ℂ) := by
  rw [mul_sub,sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Units.mul_inv]

def spectralProjector (A : Matrix ι ι ℂ) (l : ℂ) : Matrix ι ι ℂ :=
  (A.charpoly.derivative.eval l)⁻¹ • Matrix.adjugate (l • (1 : Matrix ι ι ℂ) - A)

theorem projector_conj (U : (Matrix ι ι ℂ)ˣ) (z : ι → ℂ) (hz : Function.Injective z) (i : ι) :
    spectralProjector ((U : Matrix ι ι ℂ)*Matrix.diagonal z*(↑U⁻¹ : Matrix ι ι ℂ)) (z i) =
      (U : Matrix ι ι ℂ) * Matrix.diagonal (fun j => if j = i then (1 : ℂ) else 0) * (↑U⁻¹ : Matrix ι ι ℂ) := by
  unfold spectralProjector
  have hc : ((U : Matrix ι ι ℂ)*Matrix.diagonal z*(↑U⁻¹ : Matrix ι ι ℂ)).charpoly = (Matrix.diagonal z).charpoly := by
    simpa only [Matrix.coe_units_inv] using Matrix.charpoly_units_conj U (Matrix.diagonal z)
  rw [hc, charpoly_diagonal_deriv, conjugate_scalar_shift, adjugate_units_conj,
    diagonal_adjugate_root, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    inv_mul_cancel₀ (derivativeFactor_ne_zero z hz i),one_smul]

theorem exp_diag_sum (z : ι → ℂ) :
    Matrix.diagonal (fun j => Complex.exp (z j)) =
      ∑ i, Complex.exp (z i) • Matrix.diagonal (fun j => if j = i then (1 : ℂ) else 0) := by
  ext j k
  by_cases h : j = k
  · subst k
    simp only [Matrix.diagonal_apply_eq,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  · simp [h]

theorem matrix_exp_adjugate_expansion (A : Matrix ι ι ℂ) (z : ι → ℂ)
    (hz : Function.Injective z) (hroot : ∀ i, A.charpoly.IsRoot (z i)) :
    NormedSpace.exp A = ∑ i, Complex.exp (z i) • spectralProjector A (z i) := by
  obtain ⟨U,hU⟩ := diagonalization_of_distinct_roots A z hz hroot
  rw [hU,Matrix.exp_units_conj,Matrix.exp_diagonal]
  simp_rw [projector_conj U z hz]
  have he : Matrix.diagonal (NormedSpace.exp z) = Matrix.diagonal (fun j => Complex.exp (z j)) := by
    congr 1
    funext j
    simp [Complex.exp_eq_exp_ℂ]
  rw [he,exp_diag_sum,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_smul,Matrix.smul_mul]

#print axioms diagonalization_of_distinct_roots
#print axioms adjugate_units_conj
#print axioms charpoly_diagonal_deriv
#print axioms diagonal_adjugate_root
#print axioms projector_conj
#print axioms matrix_exp_adjugate_expansion
end OracleSpectral

namespace OracleSpectral
open Matrix Polynomial NormedSpace
open scoped BigOperators Matrix.Norms.Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable section
set_option linter.unusedSectionVars false

def matrixRead (α : ι → ℂ) : Matrix ι ι ℂ →ₗ[ℂ] ℂ where
  toFun A := ∑ i, ∑ j, α i * A i j
  map_add' A B := by
    simp [Matrix.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Matrix.smul_apply, smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [RingHom.id_apply]
    ring

def pairExpRead (α : ι → ℂ) (A B : Matrix ι ι ℂ) : ℂ :=
  matrixRead α (NormedSpace.exp A * NormedSpace.exp B)

theorem pairExpRead_spectral (α : ι → ℂ) (A B : Matrix ι ι ℂ) (z w : ι → ℂ)
    (hz : Function.Injective z) (hw : Function.Injective w)
    (hroot : ∀ i, A.charpoly.IsRoot (z i)) (hroot' : ∀ i, B.charpoly.IsRoot (w i)) :
    pairExpRead α A B =
      ∑ i, ∑ j, Complex.exp (z i+w j) *
        matrixRead α (spectralProjector A (z i) * spectralProjector B (w j)) := by
  unfold pairExpRead
  rw [matrix_exp_adjugate_expansion A z hz hroot,
    matrix_exp_adjugate_expansion B w hw hroot',Matrix.sum_mul]
  simp_rw [Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul,map_sum,map_smul,smul_eq_mul,← Complex.exp_add]

theorem pencilExp_analytic (A B : Matrix ι ι ℂ) (z : ℂ) :
    AnalyticAt ℂ (fun u : ℂ => NormedSpace.exp (A+u • B)) z := by
  have h : AnalyticAt ℂ (fun u : ℂ => A+u • B) z :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  exact AnalyticAt.comp (g := NormedSpace.exp) (f := fun u : ℂ => A+u • B)
    (NormedSpace.exp_analytic (𝕂 := ℂ) (A+z • B)) h

theorem pairExpRead_analytic (α : ι → ℂ) (A B C D : Matrix ι ι ℂ) (z : ℂ) :
    AnalyticAt ℂ (fun u : ℂ => pairExpRead α (A+u • B) (C+u • D)) z := by
  exact AnalyticAt.comp (g := (matrixRead α).toContinuousLinearMap)
    (f := fun u : ℂ => NormedSpace.exp (A+u • B) * NormedSpace.exp (C+u • D))
    ((matrixRead α).toContinuousLinearMap.analyticAt _) ((pencilExp_analytic A B z).mul (pencilExp_analytic C D z))

#print axioms pairExpRead_spectral
#print axioms pairExpRead_analytic
end
end OracleSpectral

namespace OracleRootBranch
open Matrix Polynomial Filter OracleSpectral
open scoped Topology BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable section

theorem full_root_simple (A : Matrix ι ι ℂ) (z : ι → ℂ) (hz : Function.Injective z)
    (hroot : ∀ i, A.charpoly.IsRoot (z i)) (i : ι) :
    A.charpoly.derivative.eval (z i) ≠ 0 := by
  obtain ⟨U,hU⟩ := diagonalization_of_distinct_roots A z hz hroot
  have hc : A.charpoly = (Matrix.diagonal z).charpoly := by
    rw [hU]
    simpa only [Matrix.coe_units_inv] using Matrix.charpoly_units_conj U (Matrix.diagonal z)
  rw [hc,charpoly_diagonal_deriv]
  exact derivativeFactor_ne_zero z hz i

theorem root_chart (A B : Matrix ι ι ℂ) (a : ℂ) (z : ι → ℂ)
    (hz : Function.Injective z) (hroot : ∀ i, (A+a • B).charpoly.IsRoot (z i)) :
    ∃ g : ι → ℂ → ℂ, (∀ i, g i a = z i) ∧
      ∀ᶠ u in 𝓝 a, (∀ i, AnalyticAt ℂ (g i) u) ∧ Function.Injective (fun i => g i u) ∧
        (∀ i, (A+u • B).charpoly.IsRoot (g i u)) ∧
        ∀ i, (A+u • B).charpoly.derivative.eval (g i u) ≠ 0 := by
  choose g hg hga hgr using fun i => characteristic_analytic_root A B a (z i) (hroot i)
    (full_root_simple _ z hz hroot i)
  refine ⟨g,hg,?_⟩
  have ha : ∀ᶠ u in 𝓝 a, ∀ i, AnalyticAt ℂ (g i) u :=
    Filter.eventually_all.mpr fun i => (hga i).eventually_analyticAt
  have hr : ∀ᶠ u in 𝓝 a, ∀ i, (A+u • B).charpoly.IsRoot (g i u) := Filter.eventually_all.mpr hgr
  have hne (i j : ι) : ∀ᶠ u in 𝓝 a, i ≠ j → g i u ≠ g j u := by
    by_cases h : i=j
    · simp [h]
    · have hc : ContinuousAt (fun u => g i u-g j u) a := (hga i).continuousAt.sub (hga j).continuousAt
      have hh : g i a-g j a ≠ 0 := by rw [hg i,hg j]; exact sub_ne_zero.mpr (fun he => h (hz he))
      exact (hc.eventually_ne hh).mono (fun e h' _ => sub_ne_zero.mp h')
  have hpair : ∀ᶠ u in 𝓝 a, ∀ i j, i ≠ j → g i u ≠ g j u :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hne i)
  filter_upwards [ha,hr,hpair] with u hu hru hpu
  have hinj : Function.Injective (fun i => g i u) := fun i j h => by by_contra hn; exact hpu i j hn h
  exact ⟨hu,hinj,hru,fun i => full_root_simple _ _ hinj hru i⟩

#print axioms full_root_simple
#print axioms root_chart
end
end OracleRootBranch
