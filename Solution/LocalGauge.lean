module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic

@[expose] public section

namespace OracleLocalWronskian
open Matrix Filter Set
open scoped BigOperators Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable section
set_option linter.unusedSectionVars false

def coeff (A : Matrix ι ι ℂ) (b : ι → ℂ) (j : ι) : ℂ := (A.updateCol j b).det / A.det

theorem coeff_eq_inv (A : Matrix ι ι ℂ) (b : ι → ℂ) (hA : A.det ≠ 0) :
    coeff A b = A⁻¹ *ᵥ b := by
  funext j
  have h := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer A b (isUnit_iff_ne_zero.mpr hA)) j
  unfold coeff
  rw [cramer_apply] at h
  rw [← h]
  simp [Pi.smul_apply,smul_eq_mul,hA]

theorem coeff_solve (A : Matrix ι ι ℂ) (b : ι → ℂ) (hA : A.det ≠ 0) :
    A *ᵥ coeff A b = b := by
  rw [coeff_eq_inv A b hA,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),Matrix.one_mulVec]

theorem det_analytic (A : ℂ → Matrix ι ι ℂ) (x : ℂ)
    (h : ∀ i j, AnalyticAt ℂ (fun z => A z i j) x) :
    AnalyticAt ℂ (fun z => (A z).det) x := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.mul analyticAt_const
  exact Finset.analyticAt_fun_prod _ (fun i _ => h _ _)

theorem coeff_analytic (A : ℂ → Matrix ι ι ℂ) (b : ℂ → ι → ℂ) (x : ℂ)
    (hA : ∀ i j, AnalyticAt ℂ (fun z => A z i j) x)
    (hb : ∀ i, AnalyticAt ℂ (fun z => b z i) x)
    (hd : (A x).det ≠ 0) (j : ι) :
    AnalyticAt ℂ (fun z => coeff (A z) (b z) j) x := by
  unfold coeff
  apply AnalyticAt.div _ (det_analytic A x hA) hd
  apply det_analytic
  intro i k
  by_cases hk : k=j
  · subst k
    simpa using hb i
  · simpa [Matrix.updateCol_apply, hk,Ne.symm hk] using hA i k

theorem block_zero_forces_row (A : Matrix ι ι ℂ) (b c : ι → ℂ) (d : ℂ)
    (hA : A.det ≠ 0)
    (h : (Matrix.fromBlocks A (fun i (_ : Fin 1) => b i) (fun (_ : Fin 1) i => c i)
      (fun _ _ : Fin 1 => d)).det = 0) :
    d = ∑ i, c i * coeff A b i := by
  let : Invertible A := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hA)
  have hh := Matrix.det_fromBlocks₁₁ A (Matrix.of (fun i (_ : Fin 1) => b i))
    (Matrix.of (fun (_ : Fin 1) i => c i)) (Matrix.of (fun (_ _ : Fin 1) => d))
  change (Matrix.fromBlocks A (Matrix.of (fun i (_ : Fin 1) => b i))
    (Matrix.of (fun (_ : Fin 1) i => c i)) (Matrix.of (fun (_ _ : Fin 1) => d))).det = 0 at h
  rw [hh,invOf_eq_nonsing_inv] at h
  have hz := (mul_eq_zero.mp h).resolve_left hA
  rw [Matrix.det_fin_one] at hz
  simp only [Matrix.sub_apply,Matrix.mul_apply] at hz
  rw [coeff_eq_inv A b hA]
  rw [sub_eq_zero] at hz
  convert hz using 1
  · rfl
  · change (∑ i, c i * ∑ j, A⁻¹ i j*b j) = ∑ j, (∑ i, c i*A⁻¹ i j)*b j
    simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
    exact Finset.sum_comm

theorem coefficients_constant (A A' : ℂ → Matrix ι ι ℂ) (b b' : ℂ → ι → ℂ)
    (s : Set ℂ) (hs : IsOpen s) (hc : IsPreconnected s)
    (hA : ∀ x ∈ s, ∀ i j, AnalyticAt ℂ (fun y => A y i j) x)
    (hb : ∀ x ∈ s, ∀ i, AnalyticAt ℂ (fun y => b y i) x)
    (hA' : ∀ x ∈ s, ∀ i j, HasDerivAt (fun y => A y i j) (A' x i j) x)
    (hb' : ∀ x ∈ s, ∀ i, HasDerivAt (fun y => b y i) (b' x i) x)
    (hd : ∀ x ∈ s, (A x).det ≠ 0)
    (hrel : ∀ x ∈ s, A' x *ᵥ coeff (A x) (b x) = b' x) :
    ∃ c : ι → ℂ, ∀ x ∈ s, coeff (A x) (b x) = c := by
  let c := fun x j => coeff (A x) (b x) j
  have hca (x : ℂ) (hx : x ∈ s) (j : ι) : AnalyticAt ℂ (fun y => c y j) x :=
    coeff_analytic A b x (hA x hx) (hb x hx) (hd x hx) j
  have hder (x : ℂ) (hx : x ∈ s) : (fun j => deriv (fun y => c y j) x) = 0 := by
    let v := fun j => deriv (fun y => c y j) x
    have hAv : A x *ᵥ v = 0 := by
      funext i
      have hsum : HasDerivAt (fun y => ∑ j, A y i j * c y j)
          (∑ j, (A' x i j * c x j + A x i j * v j)) x := by
        apply HasDerivAt.fun_sum
        intro j _
        exact (hA' x hx i j).fun_mul (hca x hx j).hasStrictDerivAt.hasDerivAt
      have he : (fun y => ∑ j, A y i j*c y j) =ᶠ[𝓝 x] (fun y => b y i) := by
        filter_upwards [show ∀ᶠ y in 𝓝 x, y ∈ s from hs.mem_nhds hx] with y hy
        exact congrFun (coeff_solve (A y) (b y) (hd y hy)) i
      have hh := (hsum.congr_of_eventuallyEq he.symm).unique (hb' x hx i)
      have hrel' := congrFun (hrel x hx) i
      simp only [Matrix.mulVec,dotProduct] at hrel'
      rw [Finset.sum_add_distrib,hrel'] at hh
      change ∑ j, A x i j*v j = 0
      exact add_left_cancel (hh.trans (add_zero _).symm)
    have h := congrArg (fun y => (A x)⁻¹ *ᵥ y) hAv
    rwa [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hd x hx)),
      Matrix.one_mulVec,Matrix.mulVec_zero] at h
  have hconst (j : ι) : ∃ a : ℂ, ∀ x ∈ s, c x j = a :=
    hs.exists_is_const_of_deriv_eq_zero hc
      (fun x hx => (hca x hx j).differentiableAt.differentiableWithinAt)
      (fun x hx => congrFun (hder x hx) j)
  choose a ha using hconst
  exact ⟨a, fun x hx => funext (fun j => ha j x hx)⟩

#print axioms coeff_eq_inv
#print axioms coeff_solve
#print axioms coeff_analytic
#print axioms block_zero_forces_row
#print axioms coefficients_constant
end
end OracleLocalWronskian

namespace OracleLocalWronskian
open Matrix Filter Set
open scoped BigOperators Topology
variable {β : Type*} [Fintype β]
noncomputable section
set_option linter.unusedSectionVars false

def jet (r : ℕ) (f : ℂ → ℂ) (x : ℂ) : Fin r → ℂ := fun k => iteratedDeriv k.val f x

def jetMatrix (r : ℕ) (F : β → ℂ → ℂ) (x : ℂ) : Matrix (Fin r) β ℂ :=
  fun k j => jet r (F j) x k

def jetBasis (r : ℕ) (F : β → ℂ → ℂ) (e : Fin r → β) (x : ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  (jetMatrix r F x).submatrix id e

def nextBasis (r : ℕ) (F : β → ℂ → ℂ) (e : Fin r → β) (x : ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  fun k j => iteratedDeriv (k.val+1) (F (e j)) x

def nextJet (r : ℕ) (f : ℂ → ℂ) (x : ℂ) : Fin r → ℂ :=
  fun k => iteratedDeriv (k.val+1) f x

def extendBlock (r : ℕ) (F : β → ℂ → ℂ) (e : Fin r → β) (f : ℂ → ℂ) (x : ℂ) :
    Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) ℂ :=
  Matrix.fromBlocks (jetBasis r F e x) (Matrix.of (fun k (_ : Fin 1) => jet r f x k))
    (Matrix.of (fun (_ : Fin 1) j => iteratedDeriv r (F (e j)) x))
    (Matrix.of (fun (_ _ : Fin 1) => iteratedDeriv r f x))

theorem jetBasis_next_solve (r : ℕ) (F : β → ℂ → ℂ) (e : Fin r → β)
    (f : ℂ → ℂ) (x : ℂ) (hd : (jetBasis r F e x).det ≠ 0)
    (hb : (extendBlock r F e f x).det = 0) :
    nextBasis r F e x *ᵥ coeff (jetBasis r F e x) (jet r f x) = nextJet r f x := by
  funext k
  change ∑ j, iteratedDeriv (k.val+1) (F (e j)) x * coeff (jetBasis r F e x) (jet r f x) j =
    iteratedDeriv (k.val+1) f x
  by_cases h : k.val+1 < r
  · let l : Fin r := ⟨k.val+1,h⟩
    exact congrFun (coeff_solve (jetBasis r F e x) (jet r f x) hd) l
  · have he : k.val+1 = r := by omega
    rw [he]
    exact (block_zero_forces_row (jetBasis r F e x) (jet r f x)
      (fun j => iteratedDeriv r (F (e j)) x) (iteratedDeriv r f x) hd hb).symm

theorem local_jet_constant_coordinates (r : ℕ) (F : β → ℂ → ℂ) (e : Fin r → β)
    (f : ℂ → ℂ) (s : Set ℂ) (hs : IsOpen s) (hc : IsPreconnected s)
    (hF : ∀ x ∈ s, ∀ j, AnalyticAt ℂ (F j) x) (hf : ∀ x ∈ s, AnalyticAt ℂ f x)
    (hd : ∀ x ∈ s, (jetBasis r F e x).det ≠ 0)
    (hb : ∀ x ∈ s, (extendBlock r F e f x).det = 0) :
    ∃ c : Fin r → ℂ, ∀ x ∈ s, coeff (jetBasis r F e x) (jet r f x) = c := by
  apply coefficients_constant (jetBasis r F e) (nextBasis r F e) (jet r f) (nextJet r f) s hs hc
  · intro x hx i j
    change AnalyticAt ℂ (iteratedDeriv i.val (F (e j))) x
    rw [iteratedDeriv_eq_iterate]
    exact (hF x hx (e j)).iterated_deriv i.val
  · intro x hx i
    change AnalyticAt ℂ (iteratedDeriv i.val f) x
    rw [iteratedDeriv_eq_iterate]
    exact (hf x hx).iterated_deriv i.val
  · intro x hx i j
    change HasDerivAt (iteratedDeriv i.val (F (e j))) (iteratedDeriv (i.val+1) (F (e j)) x) x
    rw [iteratedDeriv_succ,iteratedDeriv_eq_iterate]
    exact ((hF x hx (e j)).iterated_deriv i.val).hasStrictDerivAt.hasDerivAt
  · intro x hx i
    change HasDerivAt (iteratedDeriv i.val f) (iteratedDeriv (i.val+1) f x) x
    rw [iteratedDeriv_succ,iteratedDeriv_eq_iterate]
    exact ((hf x hx).iterated_deriv i.val).hasStrictDerivAt.hasDerivAt
  · exact hd
  · intro x hx
    exact jetBasis_next_solve r F e f x (hd x hx) (hb x hx)

theorem local_jet_constant_gauge (r : ℕ) (F : β → ℂ → ℂ) (e : Fin r → β)
    (f : ℂ → ℂ) (s : Set ℂ) (hs : IsOpen s) (hc : IsPreconnected s)
    (hF : ∀ x ∈ s, ∀ j, AnalyticAt ℂ (F j) x) (hf : ∀ x ∈ s, AnalyticAt ℂ f x)
    (hd : ∀ x ∈ s, (jetBasis r F e x).det ≠ 0)
    (hb : ∀ x ∈ s, ∀ j, (extendBlock r F e (F j) x).det = 0)
    (hbf : ∀ x ∈ s, (extendBlock r F e f x).det = 0)
    (x y : ℂ) (hx : x ∈ s) (hy : y ∈ s) :
    ∃ U : Matrix (Fin r) (Fin r) ℂ, U.det ≠ 0 ∧
      jetMatrix r F y = U * jetMatrix r F x ∧
      jet r f y = U *ᵥ jet r f x := by
  let B := jetBasis r F e
  let U := B y * (B x)⁻¹
  have hu : U.det ≠ 0 := by
    unfold U
    rw [Matrix.det_mul]
    exact mul_ne_zero (hd y hy) (Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr (hd x hx))).ne_zero
  refine ⟨U,hu,?_,?_⟩
  · ext i j
    obtain ⟨c,hc'⟩ := local_jet_constant_coordinates r F e (F j) s hs hc hF (fun x hx => hF x hx j)
      hd (fun x hx => hb x hx j)
    have h1 : B x *ᵥ c = jet r (F j) x := by
      rw [← hc' x hx]; exact coeff_solve _ _ (hd x hx)
    have h2 : B y *ᵥ c = jet r (F j) y := by
      rw [← hc' y hy]; exact coeff_solve _ _ (hd y hy)
    have he : U *ᵥ jet r (F j) x = jet r (F j) y := by
      unfold U
      rw [← h1,Matrix.mulVec_mulVec,Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hd x hx)),Matrix.mul_one,h2]
    exact (congrFun he i).symm
  · obtain ⟨c,hc'⟩ := local_jet_constant_coordinates r F e f s hs hc hF hf hd hbf
    have h1 : B x *ᵥ c = jet r f x := by rw [← hc' x hx]; exact coeff_solve _ _ (hd x hx)
    have h2 : B y *ᵥ c = jet r f y := by rw [← hc' y hy]; exact coeff_solve _ _ (hd y hy)
    unfold U
    rw [← h1,Matrix.mulVec_mulVec,Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hd x hx)),Matrix.mul_one,h2]

#print axioms jetBasis_next_solve
#print axioms local_jet_constant_coordinates
#print axioms local_jet_constant_gauge
end
end OracleLocalWronskian
