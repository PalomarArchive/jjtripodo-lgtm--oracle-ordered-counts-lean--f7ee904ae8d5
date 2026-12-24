module
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Matrix.Normed
import all Mathlib.Analysis.Calculus.Implicit
import all Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

@[expose] public section

open Filter
open scoped Topology
namespace OracleRealRootBranch

theorem analytic_implicit_branch (f : ℝ × ℝ → ℝ) (a b : ℝ)
    (hf : AnalyticAt ℝ f (a,b))
    (hderiv : ((fderiv ℝ f (a,b)) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible) :
    ∃ g : ℝ → ℝ, g a = b ∧ AnalyticAt ℝ g a ∧
      (∀ᶠ x in 𝓝 a, f (x,g x) = f (a,b)) := by
  let K := hf.hasStrictFDerivAt
  let φ := K.implicitFunctionDataOfProdDomain hderiv
  let g := K.implicitFunctionOfProdDomain hderiv
  refine ⟨g,?_,?_,K.eventually_apply_implicitFunctionOfProdDomain hderiv⟩
  · exact (K.eventually_apply_eq_iff_implicitFunctionOfProdDomain hderiv).self_of_nhds.mp rfl
  · let e := φ.leftDeriv.equivProdOfSurjectiveOfIsCompl φ.rightDeriv φ.range_leftDeriv
      φ.range_rightDeriv φ.isCompl_ker
    have ha : AnalyticAt ℝ φ.prodFun φ.pt := by
      exact hf.prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt (a,b))
    have hfd : fderiv ℝ φ.prodFun φ.pt = (e : _ →L[ℝ] _) :=
      φ.hasStrictFDerivAt.hasFDerivAt.fderiv
    have hsymm := φ.toOpenPartialHomeomorph.analyticAt_symm'
      (i := e) φ.pt_mem_toOpenPartialHomeomorph_source ha hfd
    have hc : AnalyticAt ℝ (fun x : ℝ => (f (a,b),x)) a := analyticAt_const.prod analyticAt_id
    change AnalyticAt ℝ φ.toOpenPartialHomeomorph.symm (f (a,b),a) at hsymm
    have hcomp : AnalyticAt ℝ (fun x : ℝ => φ.toOpenPartialHomeomorph.symm (f (a,b),x)) a :=
      AnalyticAt.comp (g := φ.toOpenPartialHomeomorph.symm) (f := fun x : ℝ => (f (a,b),x)) hsymm hc
    exact AnalyticAt.comp (g := (ContinuousLinearMap.snd ℝ ℝ ℝ))
      (f := fun x : ℝ => φ.toOpenPartialHomeomorph.symm (f (a,b),x))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _) hcomp

#print axioms analytic_implicit_branch
end OracleRealRootBranch

namespace OracleRealRootBranch
open Matrix Polynomial
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable section

def charPencil (A B : Matrix ι ι ℝ) (p : ℝ × ℝ) : ℝ :=
  (Matrix.scalar ι p.2 - (A + p.1 • B)).det

theorem charPencil_eval (A B : Matrix ι ι ℝ) (a b : ℝ) :
    charPencil A B (a,b) = (A+a • B).charpoly.eval b := by
  rw [Matrix.eval_charpoly]
  rfl

theorem charPencil_analytic (A B : Matrix ι ι ℝ) (p : ℝ × ℝ) :
    AnalyticAt ℝ (charPencil A B) p := by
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
    exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt p).sub
      (analyticAt_const.add (((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt p).mul analyticAt_const))
  · simp only [Matrix.diagonal_apply,h,ite_false]
    exact analyticAt_const.sub
      (analyticAt_const.add (((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt p).mul analyticAt_const))

theorem charPencil_partial (A B : Matrix ι ι ℝ) (a b : ℝ) :
    fderiv ℝ (charPencil A B) (a,b) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
      (A+a • B).charpoly.derivative.eval b • ContinuousLinearMap.id ℝ ℝ := by
  have ha := (charPencil_analytic A B (a,b)).hasStrictFDerivAt.hasFDerivAt
  let L : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inr ℝ ℝ ℝ
  have hc : HasFDerivAt (fun y : ℝ => (a,y)) L b := by
    exact (hasFDerivAt_const a (x := b)).prodMk (hasFDerivAt_id b)
  have hh := ha.comp b hc
  have he : (fun y : ℝ => charPencil A B (a,y)) = fun y => (A+a • B).charpoly.eval y := by
    funext y
    exact charPencil_eval A B a y
  have hpol := ((A+a • B).charpoly.hasDerivAt b).hasFDerivAt
  rw [← he] at hpol
  have hp : ContinuousLinearMap.toSpanSingleton ℝ ((A+a • B).charpoly.derivative.eval b) =
      (A+a • B).charpoly.derivative.eval b • ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp
  rw [hp] at hpol
  exact hh.unique hpol

theorem characteristic_analytic_root (A B : Matrix ι ι ℝ) (a b : ℝ)
    (hr : (A+a • B).charpoly.IsRoot b)
    (hs : (A+a • B).charpoly.derivative.eval b ≠ 0) :
    ∃ g : ℝ → ℝ, g a = b ∧ AnalyticAt ℝ g a ∧
      ∀ᶠ x in 𝓝 a, (A+x • B).charpoly.IsRoot (g x) := by
  have hinv : ((fderiv ℝ (charPencil A B) (a,b)) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [charPencil_partial]
    let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hs)
    have he : (e : ℝ →L[ℝ] ℝ) = (A+a • B).charpoly.derivative.eval b • ContinuousLinearMap.id ℝ ℝ := by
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
end OracleRealRootBranch

namespace OracleRealRootBranch
open Matrix Polynomial Filter
open scoped BigOperators Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable section

theorem diagonal_simple_root (d : ι → ℝ) (hd : Function.Injective d) (i : ι) :
    (Matrix.diagonal d).charpoly.IsRoot (d i) ∧
    (Matrix.diagonal d).charpoly.derivative.eval (d i) ≠ 0 := by
  rw [Matrix.charpoly_diagonal]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => Polynomial.X - Polynomial.C (d j)) (Finset.mem_univ i)]
  constructor
  · simp [Polynomial.IsRoot]
  · rw [Polynomial.derivative_mul]
    simp only [Polynomial.derivative_sub,Polynomial.derivative_X,Polynomial.derivative_C,sub_zero,
      Polynomial.eval_add,Polynomial.eval_mul,one_mul,Polynomial.eval_sub,
      Polynomial.eval_X,Polynomial.eval_C,sub_self,zero_mul,add_zero,Polynomial.eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (hd h.symm)

theorem diagonal_perturbation_real_roots (A : Matrix ι ι ℝ) (d : ι → ℝ)
    (hd : Function.Injective d) :
    ∀ᶠ e : ℝ in 𝓝 0, ∃ z : ι → ℝ, Function.Injective z ∧
      ∀ i, (Matrix.diagonal d+e • A).charpoly.IsRoot (z i) := by
  classical
  have hs (i : ι) : (Matrix.diagonal d+(0:ℝ) • A).charpoly.IsRoot (d i) ∧
      (Matrix.diagonal d+(0:ℝ) • A).charpoly.derivative.eval (d i) ≠ 0 := by
    simpa only [zero_smul,add_zero] using diagonal_simple_root d hd i
  choose g hg hga hgr using fun i => characteristic_analytic_root (Matrix.diagonal d) A 0 (d i) (hs i).1 (hs i).2
  have hall : ∀ᶠ e : ℝ in 𝓝 0, ∀ i, (Matrix.diagonal d+e • A).charpoly.IsRoot (g i e) :=
    (Filter.eventually_all).mpr hgr
  have hne (i j : ι) : ∀ᶠ e : ℝ in 𝓝 0, i ≠ j → g i e ≠ g j e := by
    by_cases h : i=j
    · simp [h]
    · have hc : ContinuousAt (fun e => g i e-g j e) 0 := (hga i).continuousAt.sub (hga j).continuousAt
      have hh : g i 0-g j 0 ≠ 0 := by rw [hg i,hg j]; exact sub_ne_zero.mpr (fun he => h (hd he))
      have he := hc.eventually_ne hh
      exact he.mono (fun e h' _ => sub_ne_zero.mp h')
  have hpair : ∀ᶠ e : ℝ in 𝓝 0, ∀ i j, i ≠ j → g i e ≠ g j e :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hne i)
  filter_upwards [hall,hpair] with e h1 h2
  exact ⟨fun i => g i e, fun i j h => by by_contra hn; exact h2 i j hn h,h1⟩

#print axioms diagonal_simple_root
#print axioms diagonal_perturbation_real_roots
end
end OracleRealRootBranch

namespace OracleRealRootBranch
open Matrix Polynomial Filter
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable section

theorem root_scale (A : Matrix ι ι ℝ) (d : ι → ℝ) (u z : ℝ) (hu : u ≠ 0)
    (hz : (Matrix.diagonal d+u⁻¹ • A).charpoly.IsRoot z) :
      (A+u • Matrix.diagonal d).charpoly.IsRoot (u*z) := by
  change (A+u • Matrix.diagonal d).charpoly.eval (u*z) = 0
  rw [Matrix.eval_charpoly]
  have hm : Matrix.scalar ι (u*z) - (A+u • Matrix.diagonal d) =
      u • (Matrix.scalar ι z - (Matrix.diagonal d+u⁻¹ • A)) := by
    ext i j
    by_cases h : i=j
    · subst j
      simp only [Matrix.scalar_apply,Matrix.diagonal_apply_eq,Matrix.sub_apply,Matrix.add_apply,
        Matrix.smul_apply,smul_eq_mul]
      field_simp [hu]
      ring
    · simp [Matrix.scalar_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,h,smul_eq_mul,hu]
  rw [hm, Matrix.det_smul,← Matrix.eval_charpoly]
  exact mul_eq_zero_of_right _ hz

theorem real_roots_at_infinity (A : Matrix ι ι ℝ) (d : ι → ℝ)
    (hd : Function.Injective d) :
    ∀ᶠ u : ℝ in atTop, ∃ z : ι → ℝ, Function.Injective z ∧
      ∀ i, (A+u • Matrix.diagonal d).charpoly.IsRoot (z i) := by
  have h := tendsto_inv_atTop_zero.eventually (diagonal_perturbation_real_roots A d hd)
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with u hu hup
  obtain ⟨z,hz,hroot⟩ := hu
  refine ⟨fun i => u*z i,?_,fun i => root_scale A d u (z i) hup.ne' (hroot i)⟩
  intro i j hij
  exact hz (mul_left_cancel₀ hup.ne' hij)

#print axioms root_scale
#print axioms real_roots_at_infinity
end
end OracleRealRootBranch

open Matrix Polynomial
open scoped BigOperators
namespace OracleRootBounds
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem affine_root_bound (A B : Matrix ι ι ℂ) (u z : ℂ)
    (hz : (A+u • B).charpoly.IsRoot z) :
    ‖z‖ ≤ (∑ i, ∑ j, (‖A i j‖+‖B i j‖)) * (1+‖u‖) := by
  let M := A+u • B
  have hd : (Matrix.scalar ι z - M).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact hz
  by_contra! h
  let C := ∑ i, ∑ j, (‖A i j‖+‖B i j‖)
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  have hentry (i j : ι) : ‖M i j‖ ≤ (‖A i j‖+‖B i j‖)*(1+‖u‖) := by
    unfold M
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    calc
      ‖A i j + u * B i j‖ ≤ ‖A i j‖+‖u‖*‖B i j‖ := by simpa only [norm_mul] using norm_add_le (A i j) (u*B i j)
      _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg (A i j)) (norm_nonneg u), norm_nonneg (B i j)]
  have hrow (i : ι) : ∑ j, ‖M i j‖ ≤ C*(1+‖u‖) := by
    calc
      _ ≤ ∑ j, (‖A i j‖+‖B i j‖)*(1+‖u‖) := Finset.sum_le_sum fun j _ => hentry i j
      _ = (∑ j, (‖A i j‖+‖B i j‖))*(1+‖u‖) := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun j _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ i))
        (by positivity)
  apply det_ne_zero_of_sum_row_lt_diag (A := Matrix.scalar ι z - M) _ hd
  intro i
  have he : (∑ j ∈ Finset.univ.erase i, ‖(Matrix.scalar ι z - M) i j‖) =
      ∑ j ∈ Finset.univ.erase i, ‖M i j‖ := by
    apply Finset.sum_congr rfl
    intro j hj
    have hn : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
    simp [Matrix.scalar_apply,Matrix.sub_apply,hn]
  rw [he,Matrix.sub_apply,Matrix.scalar_apply,Matrix.diagonal_apply_eq]
  have hn := norm_sub_rev z (M i i)
  have htr := norm_sub_le z (M i i)
  have hdiag : ‖z‖-‖M i i‖ ≤ ‖z-M i i‖ := norm_sub_norm_le _ _
  have hr := hrow i
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)] 
  change C * (1+‖u‖) < ‖z‖ at h
  linarith

#print axioms affine_root_bound
end OracleRootBounds
