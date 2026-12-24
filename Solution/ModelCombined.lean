module
public import Solution.ActualCutoffCap
public import Solution.Base
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Asymptotics.Arith
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section




















open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace OracleTiltedPath
open OracleLaw OracleCTMC
variable {S : Type*}

theorem reward_first_split (d : S → ℝ) (i : S) (k : ℕ) (w : Fin (k+1) → S)
    (t x : ℝ) (u : Fin k → ℝ) :
    reward d i (k+1) w t (Fin.cons x u) =
      x*d i + reward d (w 0) k (fun j => w j.succ) (t-x) u := by
  have htail : (Fin.cons (α := fun _ => S) (w 0) (fun j => w j.succ)) = w := Fin.cons_self_tail w
  have he : endState i (k+1) w = endState (w 0) k (fun j => w j.succ) := by
    unfold endState
    rw [htail,← Fin.succ_last]
    simp
  unfold reward
  rw [Fin.sum_univ_succ]
  simp only [Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,Fin.castSucc_succ]
  simp_rw [htail,he]
  ring

theorem simplex_cons_iff (k : ℕ) (t x : ℝ) (u : Fin k → ℝ) :
    Fin.cons x u ∈ simplex (k+1) t ↔ x > 0 ∧ u ∈ simplex k (t-x) := by
  simp only [simplex,mem_ofPred_eq,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,Fin.sum_univ_succ]
  constructor
  · rintro ⟨⟨hx,hu⟩,hs⟩
    exact ⟨hx,hu,by linarith⟩
  · rintro ⟨hx,hu,hs⟩
    exact ⟨⟨hx,hu⟩,by linarith⟩

def tiltedIndicator (d : S → ℝ) (i : S) (k : ℕ) (w : Fin k → S) (t : ℝ)
    (u : Fin k → ℝ) : ℝ :=
  (simplex k t).indicator (fun u => Real.exp (reward d i k w t u)) u

def tiltedIntegral (d : S → ℝ) (i : S) (k : ℕ) (w : Fin k → S) (t : ℝ) : ℝ :=
  ∫ u, tiltedIndicator d i k w t u

theorem tiltedIndicator_nonpos (d : S → ℝ) (i : S) (k : ℕ) (w : Fin k → S)
    (t : ℝ) (ht : t ≤ 0) : tiltedIndicator d i k w t = 0 := by
  funext u
  have h : u ∉ simplex k t := by
    intro hu
    have hs : 0 ≤ ∑ j,u j := Finset.sum_nonneg fun j _ => (hu.1 j).le
    linarith [hu.2]
  simp [tiltedIndicator,indicator_of_notMem h]

theorem tiltedIndicator_integrable (d : S → ℝ) (i : S) (k : ℕ) (w : Fin k → S)
    (t : ℝ) : Integrable (tiltedIndicator d i k w t) volume := by
  let C : Set (Fin k → ℝ) := Set.pi univ (fun _ => Icc (0 : ℝ) t)
  have hc : IsCompact C := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hs : simplex k t ⊆ C := by
    intro u hu j _
    have h := (Finset.single_le_sum (fun a _ => (hu.1 a).le) (Finset.mem_univ j)).trans hu.2.le
    exact ⟨(hu.1 j).le,h⟩
  have hi : IntegrableOn (fun u => Real.exp (reward d i k w t u)) C :=
    (Real.continuous_exp.comp (OracleLaw.reward_continuous d i k w t)).continuousOn.integrableOn_compact hc
  exact (integrable_indicator_iff (measurable_simplex k t)).mpr (hi.mono_set hs)

theorem tiltedIntegral_zero (d : S → ℝ) (i : S) (w : Fin 0 → S) (t : ℝ) (ht : 0 < t) :
    tiltedIntegral d i 0 w t = Real.exp (t*d i) := by
  have he : simplex 0 t = univ := by ext u; simp [simplex,ht]
  unfold tiltedIntegral tiltedIndicator
  simp [he,OracleLaw.reward,OracleLaw.endState, Fin.last_zero]
  rw [volume_pi]
  simp [measureReal_def]

theorem tiltedIntegral_recurrence (d : S → ℝ) (i : S) (k : ℕ) (w : Fin (k+1) → S)
    (t : ℝ) :
    tiltedIntegral d i (k+1) w t =
      ∫ x in Ioo (0:ℝ) t, Real.exp (x*d i) *
        tiltedIntegral d (w 0) k (fun j => w j.succ) (t-x) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm _
  unfold tiltedIntegral
  rw [← he.integral_comp' (tiltedIndicator d i (k+1) w t)]
  have hi : Integrable (fun p : ℝ × (Fin k → ℝ) => tiltedIndicator d i (k+1) w t (e p)) volume :=
    he.integrable_comp_of_integrable (tiltedIndicator_integrable d i (k+1) w t)
  rw [Measure.volume_eq_prod ℝ (Fin k → ℝ), integral_prod _ hi, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards [] with x
  have heval (u : Fin k → ℝ) : e (x,u) = Fin.cons x u := by
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  by_cases hx : x ∈ Ioo (0:ℝ) t
  · simp only [indicator_of_mem hx]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with u
    rw [heval]
    by_cases hu : u ∈ simplex k (t-x)
    · simp [tiltedIndicator, simplex_cons_iff, hx.1, hu, reward_first_split, Real.exp_add]
    · simp [tiltedIndicator, simplex_cons_iff, hu]
  · rw [indicator_of_notMem hx]
    have hz : (fun u : Fin k → ℝ => tiltedIndicator d i (k+1) w t (e (x,u))) = 0 := by
      funext u
      rw [heval]
      have hnot : Fin.cons x u ∉ simplex (k+1) t := by
        intro h
        have hh := (simplex_cons_iff k t x u).mp h
        have hsu : 0 ≤ ∑ j,u j := Finset.sum_nonneg (fun j _ => (hh.2.1 j).le)
        exact hx ⟨hh.1,by linarith [hh.2.2]⟩
      simp [tiltedIndicator,indicator_of_notMem hnot]
    rw [hz]
    simp

#print axioms reward_first_split
#print axioms tiltedIndicator_integrable
#print axioms tiltedIntegral_zero
#print axioms tiltedIntegral_recurrence
end OracleTiltedPath


namespace OracleTiltedPath
open OracleLaw OracleCTMC
open MeasureTheory Set
open scoped BigOperators
variable {S : Type*}

theorem inner_tilt_eq (d : S → ℝ) (i : S) (k : ℕ) (w : Fin (k+1) → S) (t x : ℝ) :
    (∫ u, tiltedIndicator d i (k+1) w t (Fin.cons x u)) =
      (Ioo (0:ℝ) t).indicator
        (fun x => Real.exp (x*d i) * tiltedIntegral d (w 0) k (fun j => w j.succ) (t-x)) x := by
  unfold tiltedIntegral
  by_cases hx : x ∈ Ioo (0:ℝ) t
  · simp only [indicator_of_mem hx]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with u
    by_cases hu : u ∈ simplex k (t-x)
    · simp [tiltedIndicator, simplex_cons_iff, hx.1, hu, reward_first_split, Real.exp_add]
    · simp [tiltedIndicator, simplex_cons_iff, hu]
  · rw [indicator_of_notMem hx]
    have hz : (fun u : Fin k → ℝ => tiltedIndicator d i (k+1) w t (Fin.cons x u)) = 0 := by
      funext u
      have hnot : Fin.cons x u ∉ simplex (k+1) t := by
        intro h
        have hh := (simplex_cons_iff k t x u).mp h
        have hsu : 0 ≤ ∑ j,u j := Finset.sum_nonneg (fun j _ => (hh.2.1 j).le)
        exact hx ⟨hh.1,by linarith [hh.2.2]⟩
      simp [tiltedIndicator,indicator_of_notMem hnot]
    rw [hz]
    simp

theorem tilted_outer_integrable (d : S → ℝ) (i : S) (k : ℕ) (w : Fin (k+1) → S) (t : ℝ) :
    IntegrableOn (fun x => Real.exp (x*d i) * tiltedIntegral d (w 0) k (fun j => w j.succ) (t-x)) (Ioo (0:ℝ) t) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm _
  have hi : Integrable (fun p : ℝ × (Fin k → ℝ) => tiltedIndicator d i (k+1) w t (e p)) volume :=
    he.integrable_comp_of_integrable (tiltedIndicator_integrable d i (k+1) w t)
  rw [Measure.volume_eq_prod ℝ (Fin k → ℝ)] at hi
  have ho := hi.integral_prod_left
  have heval (x : ℝ) (u : Fin k → ℝ) : e (x,u) = Fin.cons x u := by
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  simp_rw [heval,inner_tilt_eq] at ho
  exact (integrable_indicator_iff measurableSet_Ioo).mp ho

#print axioms tilted_outer_integrable
end OracleTiltedPath

namespace OracleTiltedPath
open OracleLaw OracleCTMC
open MeasureTheory Set
open scoped BigOperators
variable {S : Type*} [Fintype S] [DecidableEq S]
set_option linter.unusedSectionVars false

def tiltedLevel (B : S → S → ℝ) (d : S → ℝ) (k : ℕ) (t : ℝ) (i j : S) : ℝ :=
  ∑ w : Fin k → S, if endState i k w = j then OracleWord.wordWeight B k i w *
    tiltedIntegral d i k w t else 0

theorem end_cons (i a : S) (k : ℕ) (w : Fin k → S) :
    endState i (k+1) (Fin.cons a w) = endState a k w := by
  unfold endState
  rw [← Fin.succ_last]
  simp

def consPathEquiv (k : ℕ) : S × (Fin k → S) ≃ (Fin (k+1) → S) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0,fun j => f j.succ)
  left_inv p := by rcases p with ⟨a,w⟩; simp
  right_inv f := Fin.cons_self_tail f

theorem tiltedLevel_zero (B : S → S → ℝ) (d : S → ℝ) (i j : S) (t : ℝ) (ht : 0 < t) :
    tiltedLevel B d 0 t i j = if i=j then Real.exp (t*d i) else 0 := by
  unfold tiltedLevel
  simp [endState,Fin.last_zero,OracleWord.wordWeight,tiltedIntegral_zero d i _ t ht]

theorem levelTerm_integrable (B : S → S → ℝ) (d : S → ℝ) (k : ℕ) (t : ℝ)
    (i a j : S) (w : Fin k → S) :
    IntegrableOn (fun x => Real.exp (x*d i) * (B i a *
      (if endState a k w = j then OracleWord.wordWeight B k a w * tiltedIntegral d a k w (t-x) else 0)))
        (Ioo (0:ℝ) t) := by
  by_cases he : endState a k w = j
  · simp only [he,ite_true]
    have hh := tilted_outer_integrable d i k (Fin.cons a w) t
    simp only [Fin.cons_zero,Fin.cons_succ] at hh
    have hfun : (fun x => Real.exp (x*d i) * (B i a * (OracleWord.wordWeight B k a w * tiltedIntegral d a k w (t-x)))) =
        fun x => (B i a * OracleWord.wordWeight B k a w) * (Real.exp (x*d i) * tiltedIntegral d a k w (t-x)) := by
      funext x; ring
    rw [hfun]
    exact hh.const_mul _
  · simp [he]

theorem levelTerm_integral (B : S → S → ℝ) (d : S → ℝ) (k : ℕ) (t : ℝ)
    (i a j : S) (w : Fin k → S) :
    (if endState i (k+1) (Fin.cons a w) = j then OracleWord.wordWeight B (k+1) i (Fin.cons a w) *
      tiltedIntegral d i (k+1) (Fin.cons a w) t else 0) =
    ∫ x in Ioo (0:ℝ) t, Real.exp (x*d i) * (B i a *
      (if endState a k w = j then OracleWord.wordWeight B k a w * tiltedIntegral d a k w (t-x) else 0)) := by
  rw [end_cons]
  by_cases he : endState a k w = j
  · simp only [he,ite_true,OracleWord.wordWeight,Fin.cons_zero,Fin.cons_succ,
      tiltedIntegral_recurrence]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  · simp [he]

theorem tiltedLevel_recurrence (B : S → S → ℝ) (d : S → ℝ) (k : ℕ) (t : ℝ) (i j : S) :
    tiltedLevel B d (k+1) t i j =
      ∫ x in Ioo (0:ℝ) t, Real.exp (x*d i) *
        ∑ a : S, B i a * tiltedLevel B d k (t-x) a j := by
  let f : (Fin (k+1) → S) → ℝ := fun w => if endState i (k+1) w = j then
    OracleWord.wordWeight B (k+1) i w * tiltedIntegral d i (k+1) w t else 0
  change (∑ w, f w) = _
  rw [← Equiv.sum_comp (consPathEquiv k) f, Fintype.sum_prod_type]
  change (∑ a : S, ∑ w : Fin k → S, f (Fin.cons a w)) = _
  simp_rw [f,levelTerm_integral]
  unfold tiltedLevel
  simp_rw [Finset.mul_sum]
  have hi (a : S) (w : Fin k → S) : IntegrableOn (fun x => Real.exp (x*d i) *
      (B i a * (if endState a k w = j then OracleWord.wordWeight B k a w * tiltedIntegral d a k w (t-x) else 0)))
      (Ioo (0:ℝ) t) := levelTerm_integrable B d k t i a j w
  simp_rw [← integral_finsetSum _ (fun w _ => hi _ w)]
  rw [← integral_finsetSum]
  intro a _
  apply integrable_finsetSum
  exact fun w _ => hi a w

#print axioms tiltedLevel_zero
#print axioms tiltedLevel_recurrence
end OracleTiltedPath


open NormedSpace
open scoped BigOperators Topology
noncomputable section

namespace OracleDuhamel

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

theorem exp_product_hasDerivAt (A B : R) (t s : ℝ) :
    HasDerivAt (fun u : ℝ => exp (u • A) * exp ((t-u) • (A+B)))
      (-(exp (s • A) * B * exp ((t-s) • (A+B)))) s := by
  have hA := hasDerivAt_exp_smul_const A s
  have hB := (hasDerivAt_exp_smul_const' (A+B) (t-s)).scomp s
    ((hasDerivAt_const s t).sub (hasDerivAt_id s))
  have hB' : HasDerivAt (fun u : ℝ => exp ((t-u) • (A+B)))
      (-((A+B)*exp ((t-s) • (A+B)))) s := by
    change HasDerivAt (fun u : ℝ => exp ((t-u) • (A+B))) ((0-1 : ℝ) • ((A+B)*exp ((t-s) • (A+B)))) s at hB
    simpa only [zero_sub,neg_smul,one_smul] using hB
  convert HasDerivAt.mul hA hB' using 1
  noncomm_ring

theorem exp_duhamel (A B : R) (t : ℝ) :
    exp (t • (A+B)) =
      exp (t • A) + ∫ s in (0:ℝ)..t, exp (s • A) * B * exp ((t-s) • (A+B)) := by
  have hExp (C : R) : Continuous (fun s : ℝ => exp (s • C)) :=
    continuous_iff_continuousAt.mpr (fun s => (hasDerivAt_exp_smul_const C s).continuousAt)
  have hcont : Continuous (fun s : ℝ => exp (s • A) * B * exp ((t-s) • (A+B))) :=
    ((hExp A).mul continuous_const).mul ((hExp (A+B)).comp (continuous_const.sub continuous_id))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => exp_product_hasDerivAt A B t s) (hcont.neg.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_neg] at h
  simp at h
  have h' : exp (t • (A+B)) - exp (t • A) =
      ∫ s in (0:ℝ)..t, exp (s • A) * B * exp ((t-s) • (A+B)) := by
    simp only [smul_add]
    rw [← neg_neg (exp (t • A + t • B) - exp (t • A)),neg_sub,← h,neg_neg]
  simpa [add_comm] using (sub_eq_iff_eq_add.mp h')

#print axioms exp_product_hasDerivAt
#print axioms exp_duhamel

end OracleDuhamel

namespace OracleTiltedPath
open Matrix NormedSpace MeasureTheory Set
open scoped BigOperators Matrix.Norms.Operator
variable {S : Type*} [Fintype S] [DecidableEq S]
noncomputable section
set_option linter.unusedSectionVars false

def entryL (i j : S) : Matrix S S ℝ →ₗ[ℝ] ℝ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def entryCLM (i j : S) : Matrix S S ℝ →L[ℝ] ℝ :=
  (entryL i j).toContinuousLinearMap

theorem entryCLM_apply (i j : S) (A : Matrix S S ℝ) : entryCLM i j A = A i j := rfl

def tiltedExp (B : Matrix S S ℝ) (d : S → ℝ) (t : ℝ) (i j : S) : ℝ :=
  NormedSpace.exp (t • (Matrix.diagonal d + B)) i j

theorem tiltedExp_continuous (B : Matrix S S ℝ) (d : S → ℝ) (i j : S) :
    Continuous (fun t : ℝ => tiltedExp B d t i j) := by
  have h : Continuous (fun t : ℝ => NormedSpace.exp (t • (Matrix.diagonal d+B))) :=
    continuous_iff_continuousAt.mpr (fun s => (hasDerivAt_exp_smul_const (Matrix.diagonal d+B) s).continuousAt)
  exact (entryCLM i j).continuous.comp h

theorem diagonal_exp (d : S → ℝ) (t : ℝ) :
    NormedSpace.exp (t • Matrix.diagonal d) = Matrix.diagonal (fun i => Real.exp (t*d i)) := by
  rw [← Matrix.diagonal_smul,Matrix.exp_diagonal]
  congr 1
  funext i
  simp [Real.exp_eq_exp_ℝ,Pi.smul_apply,smul_eq_mul]

theorem exp_entry_duhamel (B : Matrix S S ℝ) (d : S → ℝ) (t : ℝ) (i j : S) (ht : 0 ≤ t) :
    tiltedExp B d t i j = (if i=j then Real.exp (t*d i) else 0) +
      ∫ x in Ioo (0:ℝ) t, Real.exp (x*d i) * ∑ a, B i a * tiltedExp B d (t-x) a j := by
  let A := Matrix.diagonal d
  let kernel : ℝ → ℝ := fun x => Real.exp (x*d i) * ∑ a, B i a * tiltedExp B d (t-x) a j
  have he (x : ℝ) : (NormedSpace.exp (x • A) * B * NormedSpace.exp ((t-x) • (A+B))) i j = kernel x := by
    unfold kernel
    rw [show A = Matrix.diagonal d from rfl,diagonal_exp, mul_assoc,Matrix.diagonal_mul,Matrix.mul_apply]
    rfl
  have hD (x : ℝ) : HasDerivAt (fun s : ℝ => (NormedSpace.exp (s • A) *
      NormedSpace.exp ((t-s) • (A+B))) i j) (-kernel x) x := by
    have hh := (entryCLM i j).hasFDerivAt.comp_hasDerivAt x (OracleDuhamel.exp_product_hasDerivAt A B t x)
    change HasDerivAt (fun s : ℝ => (entryCLM i j) (NormedSpace.exp (s • A) *
      NormedSpace.exp ((t-s) • (A+B)))) ((entryCLM i j) (-(NormedSpace.exp (x • A) * B * NormedSpace.exp ((t-x) • (A+B))))) x at hh
    simp only [entryCLM_apply,Matrix.neg_apply,he] at hh
    exact hh
  have hcont : Continuous kernel := by
    unfold kernel
    apply Continuous.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))
    apply continuous_finsetSum
    intro a _
    exact continuous_const.mul ((tiltedExp_continuous B d a j).comp (continuous_const.sub continuous_id))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t)
    (fun x _ => hD x) (hcont.neg.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_neg] at h
  simp only [sub_self,zero_smul,NormedSpace.exp_zero,mul_one,one_mul,sub_zero] at h
  have h' : - (∫ x in (0:ℝ)..t, kernel x) =
      (if i=j then Real.exp (t*d i) else 0) - tiltedExp B d t i j := by
    simpa only [show A = Matrix.diagonal d from rfl,diagonal_exp,Matrix.diagonal_apply,tiltedExp] using h
  have h'' : tiltedExp B d t i j - (if i=j then Real.exp (t*d i) else 0) =
      ∫ x in (0:ℝ)..t, kernel x := by
    rw [← neg_neg (tiltedExp B d t i j - (if i=j then Real.exp (t*d i) else 0)),neg_sub,← h',neg_neg]
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo] at h''
  exact (sub_eq_iff_eq_add.mp h'').trans (add_comm _ _)

#print axioms exp_entry_duhamel
end
end OracleTiltedPath

namespace OracleTiltedPath
open NormedSpace MeasureTheory Set Filter
open scoped BigOperators Matrix.Norms.Operator Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
noncomputable section

def remainder (B : Matrix S S ℝ) (d : S → ℝ) (m : ℕ) (t : ℝ) (i j : S) : ℝ :=
  tiltedExp B d t i j - ∑ k ∈ Finset.range m, tiltedLevel B d k t i j

theorem level_kernel_integrable (B : Matrix S S ℝ) (d : S → ℝ) (k : ℕ) (t : ℝ) (i j : S) :
    IntegrableOn (fun x => Real.exp (x*d i) * ∑ a, B i a * tiltedLevel B d k (t-x) a j)
      (Ioo (0:ℝ) t) := by
  simp_rw [tiltedLevel,Finset.mul_sum]
  apply integrable_finsetSum
  intro a _
  apply integrable_finsetSum
  exact fun w _ => levelTerm_integrable B d k t i a j w

theorem exp_kernel_integrable (B : Matrix S S ℝ) (d : S → ℝ) (t : ℝ) (i j : S) :
    IntegrableOn (fun x => Real.exp (x*d i) * ∑ a, B i a * tiltedExp B d (t-x) a j)
      (Ioo (0:ℝ) t) := by
  have h (a : S) : Continuous (fun x : ℝ => B i a * tiltedExp B d (t-x) a j) :=
    continuous_const.mul ((tiltedExp_continuous B d a j).comp (continuous_const.sub continuous_id))
  have hc : Continuous (fun x : ℝ => Real.exp (x*d i) * ∑ a, B i a * tiltedExp B d (t-x) a j) :=
    (Real.continuous_exp.comp (continuous_id.mul continuous_const)).mul (continuous_finsetSum _ (fun a _ => h a))
  exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

theorem kernel_remainder_integrable (B : Matrix S S ℝ) (d : S → ℝ) (m : ℕ) (t : ℝ) (i j : S) :
    IntegrableOn (fun x => Real.exp (x*d i) * ∑ a, B i a * remainder B d m (t-x) a j)
      (Ioo (0:ℝ) t) := by
  have he : (fun x : ℝ => Real.exp (x*d i) * ∑ a, B i a * remainder B d m (t-x) a j) =
      fun x => Real.exp (x*d i) * ∑ a, B i a * tiltedExp B d (t-x) a j -
        ∑ k ∈ Finset.range m, Real.exp (x*d i) * ∑ a, B i a * tiltedLevel B d k (t-x) a j := by
    funext x
    simp_rw [remainder,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range m)]
    simp_rw [mul_sub,Finset.mul_sum]
  rw [he]
  exact (exp_kernel_integrable B d t i j).sub
    (integrable_finsetSum _ (fun k _ => level_kernel_integrable B d k t i j))

theorem remainder_recurrence (B : Matrix S S ℝ) (d : S → ℝ) (m : ℕ) (t : ℝ) (ht : 0 < t)
    (i j : S) :
    remainder B d (m+1) t i j =
      ∫ x in Ioo (0:ℝ) t, Real.exp (x*d i) * ∑ a, B i a * remainder B d m (t-x) a j := by
  unfold remainder
  rw [Finset.sum_range_succ',tiltedLevel_zero B d i j t ht,exp_entry_duhamel B d t i j ht.le]
  simp_rw [tiltedLevel_recurrence B d]
  rw [← integral_finsetSum _ (fun k _ => level_kernel_integrable B d k t i j)]
  have he : (fun x : ℝ => Real.exp (x*d i) *
      ∑ a, B i a * (tiltedExp B d (t-x) a j - ∑ k ∈ Finset.range m, tiltedLevel B d k (t-x) a j)) =
      fun x => Real.exp (x*d i) * ∑ a, B i a * tiltedExp B d (t-x) a j -
        ∑ k ∈ Finset.range m, Real.exp (x*d i) * ∑ a, B i a * tiltedLevel B d k (t-x) a j := by
    funext x
    simp_rw [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range m)]
    simp_rw [mul_sub,Finset.mul_sum]
  rw [he,integral_sub (exp_kernel_integrable B d t i j)
    (integrable_finsetSum _ (fun k _ => level_kernel_integrable B d k t i j))]
  ring

#print axioms kernel_remainder_integrable
#print axioms remainder_recurrence
end
end OracleTiltedPath

namespace OracleTiltedPath
open NormedSpace MeasureTheory Set Filter
open scoped BigOperators Matrix.Norms.Operator Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
noncomputable section

theorem simplex_beta (m : ℕ) (t : ℝ) (ht : 0 < t) :
    (∫ x in Ioo (0:ℝ) t, (t-x)^m / (m.factorial : ℝ)) =
      t^(m+1) / ((m+1).factorial : ℝ) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_div,intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x^m),
    sub_self,sub_zero,integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero m),sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have hn : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem remainder_bound (B : Matrix S S ℝ) (d : S → ℝ) (T M D β : ℝ)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hβ : 0 ≤ β)
    (hExp : ∀ t ∈ Icc (0:ℝ) T, ∀ i j, |tiltedExp B d t i j| ≤ M)
    (hDiag : ∀ x ∈ Icc (0:ℝ) T, ∀ i, Real.exp (x*d i) ≤ D)
    (hRow : ∀ i, ∑ a, |B i a| ≤ β) :
    ∀ (m : ℕ) (t : ℝ), 0 < t → t ≤ T → ∀ i j,
      |remainder B d m t i j| ≤ M * (D*β)^m * t^m / (m.factorial : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro t ht htT i j
    simpa [remainder] using hExp t ⟨ht.le,htT⟩ i j
  | succ m ih =>
    intro t ht htT i j
    let f : ℝ → ℝ := fun x => Real.exp (x*d i) * ∑ a, B i a * remainder B d m (t-x) a j
    let g : ℝ → ℝ := fun x => (M * (D*β)^(m+1)) * ((t-x)^m / (m.factorial : ℝ))
    have hfi : IntegrableOn f (Ioo (0:ℝ) t) := kernel_remainder_integrable B d m t i j
    have hg : Continuous g := by unfold g; fun_prop
    have hgi : IntegrableOn g (Ioo (0:ℝ) t) :=
      (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hfg : ∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) t)), ‖f x‖ ≤ g x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx0 : 0 < x := hx.1
      have hxt : x < t := hx.2
      have hs : 0 < t-x := sub_pos.mpr hxt
      have hsT : t-x ≤ T := by linarith
      have hD' := hDiag x ⟨hx0.le,hxt.le.trans htT⟩ i
      let r := M*(D*β)^m*(t-x)^m/(m.factorial : ℝ)
      have hr : 0 ≤ r := by unfold r; positivity
      have hsum : |∑ a, B i a * remainder B d m (t-x) a j| ≤ β*r := by
        calc
          _ ≤ ∑ a, |B i a * remainder B d m (t-x) a j| :=
            Finset.abs_sum_le_sum_abs _ _
          _ = ∑ a, |B i a| * |remainder B d m (t-x) a j| := by simp_rw [abs_mul]
          _ ≤ ∑ a, |B i a| * r := Finset.sum_le_sum (fun a _ =>
            mul_le_mul_of_nonneg_left (ih (t-x) hs hsT a j) (abs_nonneg _))
          _ = (∑ a, |B i a|) * r := by rw [Finset.sum_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (hRow i) hr
      rw [Real.norm_eq_abs]
      unfold f g
      rw [abs_mul,abs_of_nonneg (Real.exp_pos _).le]
      calc
        _ ≤ Real.exp (x*d i) * (β*r) := mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
        _ ≤ D * (β*r) := mul_le_mul_of_nonneg_right hD' (mul_nonneg hβ hr)
        _ = _ := by unfold r; rw [pow_succ]; ring
    rw [remainder_recurrence B d m t ht i j]
    change |∫ x in Ioo (0:ℝ) t, f x| ≤ _
    calc
      _ = ‖∫ x in Ioo (0:ℝ) t, f x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in Ioo (0:ℝ) t, ‖f x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioo (0:ℝ) t, g x := integral_mono_ae hfi.norm hgi hfg
      _ = _ := by
        unfold g
        rw [integral_const_mul,simplex_beta m t ht]
        ring

theorem tiltedLevel_nonneg (B : Matrix S S ℝ) (hB : ∀ i j, 0 ≤ B i j)
    (d : S → ℝ) (k : ℕ) (t : ℝ) (i j : S) : 0 ≤ tiltedLevel B d k t i j := by
  unfold tiltedLevel
  apply Finset.sum_nonneg
  intro w _
  split_ifs
  · apply mul_nonneg (OracleWord.wordWeight_nonneg B hB k i w)
    apply integral_nonneg
    intro u
    unfold tiltedIndicator
    exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  · exact le_rfl

theorem tiltedLevel_hasSum (B : Matrix S S ℝ) (hB : ∀ i j, 0 ≤ B i j) (d : S → ℝ)
    (t : ℝ) (ht : 0 < t) (i j : S) :
    HasSum (fun k => tiltedLevel B d k t i j) (tiltedExp B d t i j) := by
  classical
  have hb (a b : S) : ∃ M : ℝ, ∀ s ∈ Icc (0:ℝ) t, ‖tiltedExp B d s a b‖ ≤ M :=
    isCompact_Icc.exists_bound_of_continuousOn (tiltedExp_continuous B d a b).continuousOn
  choose C hC using hb
  let M := ∑ a : S, ∑ b : S, max (C a b) 0
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hE (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) (a b : S) : |tiltedExp B d s a b| ≤ M := by
    calc
      _ = ‖tiltedExp B d s a b‖ := (Real.norm_eq_abs _).symm
      _ ≤ C a b := hC a b s hs
      _ ≤ max (C a b) 0 := le_max_left _ _
      _ ≤ ∑ v : S, max (C a v) 0 := Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ b)
      _ ≤ M := Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => le_max_right _ _)) (Finset.mem_univ a)
  let D := Real.exp (t*∑ a : S, |d a|)
  let β := ∑ a : S, ∑ b : S, |B a b|
  have hD : 0 ≤ D := (Real.exp_pos _).le
  have hβ : 0 ≤ β := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdiag (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) (a : S) : Real.exp (s*d a) ≤ D := by
    apply Real.exp_le_exp.mpr
    calc
      s*d a ≤ s*|d a| := mul_le_mul_of_nonneg_left (le_abs_self _) hs.1
      _ ≤ t*|d a| := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)
      _ ≤ t*∑ a : S, |d a| := mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun a : S => |d a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)) ht.le
  have hrow (a : S) : ∑ b, |B a b| ≤ β :=
    Finset.single_le_sum (f := fun a : S => ∑ b : S, |B a b|) (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ a)
  have hR (m : ℕ) := remainder_bound B d t M D β hM hD hβ hE hdiag hrow m t ht le_rfl i j
  have hSm : Summable (fun m : ℕ => M * ((D*β*t)^m / (m.factorial : ℝ))) :=
    (NormedSpace.expSeries_div_summable (D*β*t)).mul_left M
  have hlim : Tendsto (fun m : ℕ => M*(D*β)^m*t^m/(m.factorial : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_pow,← mul_assoc,mul_div_assoc] using hSm.tendsto_atTop_zero
  have habs : Tendsto (fun m : ℕ => |remainder B d m t i j|) atTop (𝓝 0) :=
    squeeze_zero (fun m => abs_nonneg _) hR hlim
  have hrem : Tendsto (fun m : ℕ => remainder B d m t i j) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)
  have hp := (tendsto_const_nhds (x := tiltedExp B d t i j)).sub hrem
  have he (m : ℕ) : tiltedExp B d t i j - remainder B d m t i j =
      ∑ k ∈ Finset.range m, tiltedLevel B d k t i j := by unfold remainder; ring
  simp_rw [he,sub_zero] at hp
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun k => tiltedLevel_nonneg B hB d k t i j) _).mpr hp

#print axioms remainder_bound
#print axioms tiltedLevel_hasSum
end
end OracleTiltedPath

namespace OracleTiltedPath
open OracleLaw OracleCTMC OraclePhysical OracleAssembly
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Matrix.Norms.Operator
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
noncomputable section
set_option linter.unusedSectionVars false

def shiftedReporter (d : S → ℝ) (u Λ : ℝ) (i : S) : ℝ := u*d i - Λ
def scaledTransition (P : S → S → ℝ) (Λ : ℝ) : S → S → ℝ := fun i j => Λ*P i j

theorem reward_shift (d : S → ℝ) (u Λ : ℝ) (i : S) (k : ℕ) (w : Fin k → S)
    (t : ℝ) (h : Fin k → ℝ) :
    reward (shiftedReporter d u Λ) i k w t h = u * reward d i k w t h - Λ*t := by
  unfold reward shiftedReporter
  have hh (j : Fin k) :
      ((u*d (Fin.cons (α := fun _ => S) i w j.castSucc)-Λ)-(u*d (endState i k w)-Λ))*h j =
        u*((d (Fin.cons (α := fun _ => S) i w j.castSucc)-d (endState i k w))*h j) := by ring
  simp_rw [hh,← Finset.mul_sum]
  ring

theorem scaled_word (P : S → S → ℝ) (Λ : ℝ) (k : ℕ) (i : S) (w : Fin k → S) :
    OracleWord.wordWeight (scaledTransition P Λ) k i w = Λ^k * OracleWord.wordWeight P k i w := by
  induction k generalizing i with
  | zero => simp [OracleWord.wordWeight]
  | succ k ih =>
    simp only [OracleWord.wordWeight]
    rw [ih,pow_succ]
    unfold scaledTransition
    ring

theorem tiltedIntegral_shift_lintegral (d : S → ℝ) (u Λ : ℝ) (i : S) (k : ℕ)
    (w : Fin k → S) (t : ℝ) :
    ENNReal.ofReal (tiltedIntegral (shiftedReporter d u Λ) i k w t) =
      ENNReal.ofReal (Real.exp (-Λ*t)) *
        ∫⁻ h, ENNReal.ofReal (Real.exp (u*reward d i k w t h)) ∂volume.restrict (simplex k t) := by
  unfold tiltedIntegral tiltedIndicator
  rw [integral_indicator (measurable_simplex k t)]
  have hi := tiltedIndicator_integrable (shiftedReporter d u Λ) i k w t
  unfold tiltedIndicator at hi
  have hint : IntegrableOn (fun h => Real.exp (reward (shiftedReporter d u Λ) i k w t h)) (simplex k t) :=
    (integrable_indicator_iff (measurable_simplex k t)).mp hi
  rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (fun h => (Real.exp_pos _).le))]
  have hm : Measurable (fun h : Fin k → ℝ => ENNReal.ofReal (Real.exp (u*reward d i k w t h))) :=
    (Real.continuous_exp.comp (continuous_const.mul (reward_continuous d i k w t))).measurable.ennreal_ofReal
  rw [← lintegral_const_mul _ hm]
  apply lintegral_congr
  intro h
  rw [reward_shift,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  congr 2
  ring

def latentTilt (P : S → S → ℝ) (d : S → ℝ) (i j : S) (Λ t u : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (u*x)) ∂endRewardLaw P d i j Λ t

theorem tilted_word_measure (P : S → S → ℝ) (d : S → ℝ) (i j : S) (Λ t u : ℝ)
    (hΛ : 0 ≤ Λ) (hP : ∀ i j, 0 ≤ P i j) (k : ℕ) (w : Fin k → S) :
    (∫⁻ p : ℝ × S, (Prod.snd ⁻¹' {j}).indicator
      (fun p => ENNReal.ofReal (Real.exp (u*p.1))) p ∂pathMeasure P d i Λ t k w) =
    ENNReal.ofReal (if endState i k w = j then OracleWord.wordWeight (scaledTransition P Λ) k i w *
      tiltedIntegral (shiftedReporter d u Λ) i k w t else 0) := by
  let g := fun p : ℝ × S => (Prod.snd ⁻¹' {j}).indicator
      (fun p => ENNReal.ofReal (Real.exp (u*p.1))) p
  have hg : Measurable g := (by fun_prop : Measurable (fun p : ℝ × S => ENNReal.ofReal (Real.exp (u*p.1)))).indicator
    (measurable_snd (measurableSet_singleton _))
  change (∫⁻ p, g p ∂pathMeasure P d i Λ t k w) = _
  unfold pathMeasure
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_map hg
    ((reward_continuous d i k w t).measurable.prodMk measurable_const)]
  by_cases he : endState i k w = j
  · simp only [he,ite_true]
    have hfun : (fun h : Fin k → ℝ => g (reward d i k w t h,j)) =
        fun h => ENNReal.ofReal (Real.exp (u*reward d i k w t h)) := by
      funext h
      simp [g]
    rw [hfun,scaled_word,ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hΛ k) (OracleWord.wordWeight_nonneg P hP k i w)),
      tiltedIntegral_shift_lintegral]
    rw [mul_assoc (Real.exp (-Λ*t)), ENNReal.ofReal_mul (Real.exp_pos _).le]
    ac_rfl
  · have hfun : (fun h : Fin k → ℝ => g (reward d i k w t h,endState i k w)) = 0 := by
      funext h
      simp [g,he]
    rw [hfun]
    change _ * (∫⁻ h : Fin k → ℝ, (0 : ℝ≥0∞) ∂volume.restrict (simplex k t)) = _
    simp [he]

theorem latentTilt_eq_series (P : S → S → ℝ) (d : S → ℝ) (i j : S) (Λ t u : ℝ)
    (hΛ : 0 ≤ Λ) (hP : ∀ i j, 0 ≤ P i j) :
    latentTilt P d i j Λ t u =
      ∑' k : ℕ, ENNReal.ofReal (tiltedLevel (scaledTransition P Λ) (shiftedReporter d u Λ) k t i j) := by
  unfold latentTilt endRewardLaw
  rw [lintegral_map (by fun_prop) measurable_fst,
    ← lintegral_indicator (measurable_snd (measurableSet_singleton j)),uniformizedLaw,
    lintegral_sum_measure]
  simp_rw [lintegral_sum_measure,tsum_fintype,tilted_word_measure P d i j Λ t u hΛ hP]
  apply tsum_congr
  intro k
  unfold tiltedLevel
  rw [ENNReal.ofReal_sum_of_nonneg]
  intro w _
  split_ifs
  · apply mul_nonneg
    · rw [scaled_word]
      exact mul_nonneg (pow_nonneg hΛ k) (OracleWord.wordWeight_nonneg P hP k i w)
    · apply integral_nonneg
      intro h
      unfold tiltedIndicator
      exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  · exact le_rfl

theorem latentTilt_eq_matrix_exp (P : S → S → ℝ) (d : S → ℝ) (i j : S) (Λ t u : ℝ)
    (hΛ : 0 ≤ Λ) (hP : ∀ i j, 0 ≤ P i j) (ht : 0 < t) :
    latentTilt P d i j Λ t u =
      ENNReal.ofReal ((NormedSpace.exp (t • (Matrix.of (generator P Λ) +
        (u • Matrix.diagonal d : Matrix S S ℝ))) : Matrix S S ℝ) i j) := by
  have hb : ∀ i j, 0 ≤ scaledTransition P Λ i j := fun i j => mul_nonneg hΛ (hP i j)
  have hs := tiltedLevel_hasSum (scaledTransition P Λ) hb (shiftedReporter d u Λ) t ht i j
  rw [latentTilt_eq_series P d i j Λ t u hΛ hP,
    ← ENNReal.ofReal_tsum_of_nonneg (fun k => tiltedLevel_nonneg (scaledTransition P Λ) hb _ k t i j) hs.summable,
    hs.tsum_eq]
  unfold tiltedExp
  have hmatrix : Matrix.diagonal (shiftedReporter d u Λ) + Matrix.of (scaledTransition P Λ) =
      Matrix.of (generator P Λ) + (u • Matrix.diagonal d : Matrix S S ℝ) := by
    apply Matrix.ext
    intro a b
    by_cases h : a=b
    · subst b
      simp [shiftedReporter,scaledTransition,generator,Matrix.add_apply,Matrix.smul_apply]
      ring
    · simp [scaledTransition,generator,Matrix.add_apply,Matrix.smul_apply,h]
  change ENNReal.ofReal ((NormedSpace.exp (t • (Matrix.diagonal (shiftedReporter d u Λ) + Matrix.of (scaledTransition P Λ))) : Matrix S S ℝ) i j) = _
  rw [hmatrix]

#print axioms reward_shift
#print axioms tiltedIntegral_shift_lintegral
#print axioms latentTilt_eq_series
#print axioms latentTilt_eq_matrix_exp
end
end OracleTiltedPath

namespace OracleTiltedPath
open OracleLaw OraclePhysical OracleAssembly
open MeasureTheory Set Filter NormedSpace
open scoped BigOperators ENNReal Matrix.Norms.Operator
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
noncomputable section
set_option linter.unusedSectionVars false

theorem rewardTilt_eq_sum (P : S → S → ℝ) (d : S → ℝ) (i : S) (Λ t u : ℝ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (u*x)) ∂rewardLaw P d i Λ t) =
      ∑ j, latentTilt P d i j Λ t u := by
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (u*x))) := by fun_prop
  unfold rewardLaw latentTilt endRewardLaw
  rw [lintegral_map hm measurable_fst]
  simp_rw [lintegral_map hm measurable_fst, ← lintegral_indicator (measurable_snd (measurableSet_singleton _))]
  rw [← lintegral_finsetSum]
  · apply lintegral_congr
    intro p
    rw [Finset.sum_eq_single p.2]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · intro j _
    exact (hm.comp measurable_fst).indicator (measurable_snd (measurableSet_singleton _))

theorem firstEndTilt_eq_sum (P : S → S → ℝ) (d π : S → ℝ) (j : S) (Λ t u : ℝ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (u*x)) ∂firstEnd P d π Λ t j) =
      ∑ i, ENNReal.ofReal (π i) * latentTilt P d i j Λ t u := by
  unfold firstEnd weightedEnd latentTilt
  rw [lintegral_sum_measure,tsum_fintype]
  simp [lintegral_smul_measure,smul_eq_mul]

theorem twoBinTilt (F G : S → Measure ℝ) [∀ j, SFinite (G j)] (u v : ℝ) :
    (∫⁻ x : ℝ × ℝ, ENNReal.ofReal (Real.exp (u*x.1+v*x.2)) ∂twoBinLaw F G) =
      ∑ j, (∫⁻ x, ENNReal.ofReal (Real.exp (u*x)) ∂F j) *
        ∫⁻ y, ENNReal.ofReal (Real.exp (v*y)) ∂G j := by
  unfold twoBinLaw
  rw [lintegral_sum_measure,tsum_fintype]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hf : AEMeasurable (fun x : ℝ => ENNReal.ofReal (Real.exp (u*x))) (F j) :=
    (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (u*x)))).aemeasurable
  have hg : AEMeasurable (fun x : ℝ => ENNReal.ofReal (Real.exp (v*x))) (G j) :=
    (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (v*x)))).aemeasurable
  exact lintegral_prod_mul hf hg

def generatorTiltMatrix (Q : S → S → ℝ) (d : S → ℝ) (t u : ℝ) : Matrix S S ℝ :=
  NormedSpace.exp (t • (Matrix.of Q + (u • Matrix.diagonal d : Matrix S S ℝ)))

theorem actual_switch_mgf (Q1 Q2 : S → S → ℝ) (d1 d2 π : S → ℝ)
    (hQ1 : ∀ i j, i ≠ j → 0 ≤ Q1 i j) (hQ2 : ∀ i j, i ≠ j → 0 ≤ Q2 i j)
    (hr1 : ∀ i, ∑ j, Q1 i j = 0) (hr2 : ∀ i, ∑ j, Q2 i j = 0)
    (t1 t2 u v : ℝ) (ht1 : 0 < t1) (ht2 : 0 < t2) :
    let F := firstEnd (uniformizationTransition Q1) d1 π (uniformizationRate Q1) t1
    let G : S → Measure ℝ := fun j => rewardLaw (uniformizationTransition Q2) d2 j (uniformizationRate Q2) t2
    (∫⁻ x : ℝ × ℝ, ENNReal.ofReal (Real.exp (u*x.1+v*x.2)) ∂twoBinLaw F G) =
      ∑ j, (∑ i, ENNReal.ofReal (π i) * ENNReal.ofReal (generatorTiltMatrix Q1 d1 t1 u i j)) *
        ∑ k, ENNReal.ofReal (generatorTiltMatrix Q2 d2 t2 v j k) := by
  dsimp only
  obtain ⟨hl1,hp1,hrow1,hg1⟩ := canonical_uniformization_valid Q1 hQ1 hr1
  obtain ⟨hl2,hp2,hrow2,hg2⟩ := canonical_uniformization_valid Q2 hQ2 hr2
  have : ∀ i, IsFiniteMeasure (rewardLaw (uniformizationTransition Q2) d2 i (uniformizationRate Q2) t2) :=
    fun i => rewardLaw_finite _ _ i _ _ hl2.le ht2 hp2 hrow2
  rw [twoBinTilt]
  simp_rw [firstEndTilt_eq_sum,rewardTilt_eq_sum,
    latentTilt_eq_matrix_exp (uniformizationTransition Q1) d1 _ _ _ _ u hl1.le hp1 ht1,
    latentTilt_eq_matrix_exp (uniformizationTransition Q2) d2 _ _ _ _ v hl2.le hp2 ht2]
  unfold generatorTiltMatrix
  have hg1' : Matrix.of (generator (uniformizationTransition Q1) (uniformizationRate Q1)) = Matrix.of Q1 := congrArg Matrix.of hg1
  have hg2' : Matrix.of (generator (uniformizationTransition Q2) (uniformizationRate Q2)) = Matrix.of Q2 := congrArg Matrix.of hg2
  rw [hg1',hg2']

#print axioms rewardTilt_eq_sum
#print axioms twoBinTilt
#print axioms actual_switch_mgf
end
end OracleTiltedPath

namespace OracleTiltedPath
open OracleLaw OraclePhysical OracleAssembly
open MeasureTheory Set Filter NormedSpace
open scoped BigOperators ENNReal Matrix.Norms.Operator
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
noncomputable section
set_option linter.unusedSectionVars false

theorem generatorTilt_nonneg (Q : S → S → ℝ) (d : S → ℝ) (i j : S) (t u : ℝ)
    (hQ : ∀ i j, i ≠ j → 0 ≤ Q i j) (hr : ∀ i, ∑ j, Q i j = 0) (ht : 0 < t) :
    0 ≤ generatorTiltMatrix Q d t u i j := by
  obtain ⟨hΛ,hP,hrow,hgen⟩ := canonical_uniformization_valid Q hQ hr
  let P := uniformizationTransition Q
  let Λ := uniformizationRate Q
  have hb : ∀ i j, 0 ≤ scaledTransition P Λ i j := fun i j => mul_nonneg hΛ.le (hP i j)
  have hs := tiltedLevel_hasSum (scaledTransition P Λ) hb (shiftedReporter d u Λ) t ht i j
  have hn : 0 ≤ ∑' k : ℕ, tiltedLevel (scaledTransition P Λ) (shiftedReporter d u Λ) k t i j := tsum_nonneg (fun k => tiltedLevel_nonneg (scaledTransition P Λ) hb (shiftedReporter d u Λ) k t i j)
  rw [hs.tsum_eq] at hn
  unfold generatorTiltMatrix tiltedExp at *
  have hmatrix : Matrix.diagonal (shiftedReporter d u Λ) + Matrix.of (scaledTransition P Λ) =
      Matrix.of Q + (u • Matrix.diagonal d : Matrix S S ℝ) := by
    have he : Matrix.of (generator P Λ) = Matrix.of Q := congrArg Matrix.of hgen
    rw [← he]
    apply Matrix.ext
    intro a b
    by_cases hh : a=b
    · subst b
      simp [shiftedReporter,scaledTransition,generator,Matrix.add_apply,Matrix.smul_apply]
      ring
    · simp [scaledTransition,generator,Matrix.add_apply,Matrix.smul_apply,hh]
  change 0 ≤ ((NormedSpace.exp (t • (Matrix.diagonal (shiftedReporter d u Λ) + Matrix.of (scaledTransition P Λ))) : Matrix S S ℝ) i j) at hn
  rw [hmatrix] at hn
  exact hn

def jointScalarMgf (Q1 Q2 : S → S → ℝ) (d1 d2 π : S → ℝ) (t1 t2 u v : ℝ) : ℝ :=
  ∑ j, (∑ i, π i * generatorTiltMatrix Q1 d1 t1 u i j) *
    ∑ k, generatorTiltMatrix Q2 d2 t2 v j k

theorem actual_switch_mgf_real (Q1 Q2 : S → S → ℝ) (d1 d2 π : S → ℝ)
    (hQ1 : ∀ i j, i ≠ j → 0 ≤ Q1 i j) (hQ2 : ∀ i j, i ≠ j → 0 ≤ Q2 i j)
    (hr1 : ∀ i, ∑ j, Q1 i j = 0) (hr2 : ∀ i, ∑ j, Q2 i j = 0)
    (hd1 : ∀ i, 0 ≤ d1 i) (hd2 : ∀ i, 0 ≤ d2 i) (hπ : ∀ i, 0 ≤ π i)
    (t1 t2 u v : ℝ) (ht1 : 0 < t1) (ht2 : 0 < t2) :
    let F := firstEnd (uniformizationTransition Q1) d1 π (uniformizationRate Q1) t1
    let G : S → Measure ℝ := fun j => rewardLaw (uniformizationTransition Q2) d2 j (uniformizationRate Q2) t2
    (∫ x : ℝ × ℝ, Real.exp (u*x.1+v*x.2) ∂twoBinLaw F G) =
      jointScalarMgf Q1 Q2 d1 d2 π t1 t2 u v := by
  dsimp only
  let P1 := uniformizationTransition Q1
  let P2 := uniformizationTransition Q2
  let L1 := uniformizationRate Q1
  let L2 := uniformizationRate Q2
  let F := firstEnd P1 d1 π L1 t1
  let G : S → Measure ℝ := fun j => rewardLaw P2 d2 j L2 t2
  let μ := twoBinLaw F G
  change (∫ x : ℝ × ℝ, Real.exp (u*x.1+v*x.2) ∂μ) = _
  obtain ⟨hl1,hp1,hrow1,_⟩ := canonical_uniformization_valid Q1 hQ1 hr1
  obtain ⟨hl2,hp2,hrow2,_⟩ := canonical_uniformization_valid Q2 hQ2 hr2
  have : ∀ i, IsFiniteMeasure (F i) := fun i => firstEnd_finite P1 d1 π i L1 t1 hl1.le ht1 hp1 hrow1
  have : ∀ i, IsFiniteMeasure (G i) := fun i => rewardLaw_finite P2 d2 i L2 t2 hl2.le ht2 hp2 hrow2
  have : IsFiniteMeasure μ := twoBinLaw_finite F G
  let B := ∑ i : S, (d1 i+d2 i)
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => add_nonneg (hd1 i) (hd2 i)
  have hb (i : S) : d1 i + d2 i ≤ B :=
    Finset.single_le_sum (f := fun a : S => d1 a+d2 a) (fun a _ => add_nonneg (hd1 a) (hd2 a)) (Finset.mem_univ i)
  have hd1B (i : S) : d1 i ≤ B := le_trans (le_add_of_nonneg_right (hd2 i)) (hb i)
  have hd2B (i : S) : d2 i ≤ B := le_trans (le_add_of_nonneg_left (hd1 i)) (hb i)
  let M := max t1 t2 * B
  have h1M : t1*B ≤ M := mul_le_mul_of_nonneg_right (le_max_left _ _) hB
  have h2M : t2*B ≤ M := mul_le_mul_of_nonneg_right (le_max_right _ _) hB
  have hSup := twoBinLaw_support_box F G M
    (fun i => support_of_larger _ h1M (firstEnd_support P1 d1 B hd1 hd1B π i L1 t1))
    (fun i => support_of_larger _ h2M (rewardLaw_support P2 d2 B hd2 hd2B i L2 t2))
  let f : ℝ × ℝ → ℝ := fun x => Real.exp (u*x.1+v*x.2)
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact
    (Icc (0:ℝ) M ×ˢ Icc (0:ℝ) M)).exists_bound_of_continuousOn hf.continuousOn
  have hi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C (hSup.mono (fun x hx => hC x hx))
  have hn : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall fun x => (Real.exp_pos _).le
  have h := actual_switch_mgf Q1 Q2 d1 d2 π hQ1 hQ2 hr1 hr2 t1 t2 u v ht1 ht2
  change (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = _ at h
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at h
  have hE1 (i j : S) : 0 ≤ generatorTiltMatrix Q1 d1 t1 u i j := generatorTilt_nonneg Q1 d1 i j t1 u hQ1 hr1 ht1
  have hE2 (j k : S) : 0 ≤ generatorTiltMatrix Q2 d2 t2 v j k := generatorTilt_nonneg Q2 d2 j k t2 v hQ2 hr2 ht2
  have hF (j : S) : (∑ i, ENNReal.ofReal (π i) * ENNReal.ofReal (generatorTiltMatrix Q1 d1 t1 u i j)) =
      ENNReal.ofReal (∑ i, π i * generatorTiltMatrix Q1 d1 t1 u i j) := by
    simp_rw [← ENNReal.ofReal_mul (hπ _)]
    symm
    exact ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hπ i) (hE1 i j))
  have hG (j : S) : (∑ k, ENNReal.ofReal (generatorTiltMatrix Q2 d2 t2 v j k)) =
      ENNReal.ofReal (∑ k, generatorTiltMatrix Q2 d2 t2 v j k) :=
    (ENNReal.ofReal_sum_of_nonneg (fun k _ => hE2 j k)).symm
  have hnF (j : S) : 0 ≤ ∑ i, π i * generatorTiltMatrix Q1 d1 t1 u i j :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hπ i) (hE1 i j)
  have hnG (j : S) : 0 ≤ ∑ k, generatorTiltMatrix Q2 d2 t2 v j k := Finset.sum_nonneg fun k _ => hE2 j k
  simp_rw [hF,hG,← ENNReal.ofReal_mul (hnF _)] at h
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hnF j) (hnG j))] at h
  change ENNReal.ofReal (∫ x,f x ∂μ) = ENNReal.ofReal (jointScalarMgf Q1 Q2 d1 d2 π t1 t2 u v) at h
  have hnS : 0 ≤ jointScalarMgf Q1 Q2 d1 d2 π t1 t2 u v := Finset.sum_nonneg fun j _ => mul_nonneg (hnF j) (hnG j)
  have hR := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hn),ENNReal.toReal_ofReal hnS] at hR
  exact hR

#print axioms generatorTilt_nonneg
#print axioms actual_switch_mgf_real
end
end OracleTiltedPath


open MeasureTheory Set
open scoped ENNReal BigOperators NNReal
noncomputable section

namespace OraclePoissonMoments

def scalarMass (x : ℝ) (n : ℕ) : ℝ := Real.exp (-x) * x^n / (n.factorial : ℝ)

theorem scalarMass_nonneg (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 0 ≤ scalarMass x n := by
  unfold scalarMass
  positivity

theorem scalarMass_sum (x : ℝ) (hx : 0 ≤ x) :
    ∑' n : ℕ, ENNReal.ofReal (scalarMass x n) = 1 := by
  have hs : HasSum (fun n : ℕ => scalarMass x n) 1 := by
    let r : ℝ≥0 := ⟨x,hx⟩
    exact ProbabilityTheory.hasSum_one_poissonMeasure r
  rw [← ENNReal.ofReal_tsum_of_nonneg (scalarMass_nonneg x hx) hs.summable, hs.tsum_eq, ENNReal.ofReal_one]

theorem factorial_shift (x : ℝ) (n p : ℕ) :
    ((n+p).descFactorial p : ℝ) * scalarMass x (n+p) = x^p * scalarMass x n := by
  have hnat := Nat.factorial_mul_descFactorial (n := n+p) (k := p) (by omega)
  rw [Nat.add_sub_cancel] at hnat
  have hcast : (n.factorial : ℝ) * ((n+p).descFactorial p : ℝ) = ((n+p).factorial : ℝ) := by
    exact_mod_cast hnat
  unfold scalarMass
  rw [pow_add, ← hcast]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hp : ((n+p).descFactorial p : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_eq_zero_iff_lt.not.mpr (by omega : ¬ n+p < p))
  field_simp [hn,hp]

theorem tsum_shift_zero (f : ℕ → ℝ≥0∞) (p : ℕ) (h : ∀ n < p, f n = 0) :
    ∑' n : ℕ, f n = ∑' n : ℕ, f (n+p) := by
  induction p generalizing f with
  | zero => simp
  | succ p ih =>
    have hzero : f 0 = 0 := h 0 (by omega)
    have hs (n : ℕ) (hn : n < p) : f (n+1) = 0 := h (n+1) (by omega)
    calc
      (∑' n : ℕ, f n) = f 0 + ∑' n : ℕ, f (n+1) := tsum_eq_zero_add' CompleteLattice.summable
      _ = ∑' n : ℕ, f (n+1) := by rw [hzero,zero_add]
      _ = ∑' n : ℕ, f (n+p+1) := ih (fun n => f (n+1)) hs
      _ = _ := by simp [Nat.add_assoc]

theorem scalar_factorial_moment (x : ℝ) (hx : 0 ≤ x) (p : ℕ) :
    ∑' n : ℕ, ENNReal.ofReal ((n.descFactorial p : ℝ) * scalarMass x n) =
      ENNReal.ofReal (x^p) := by
  let f : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((n.descFactorial p : ℝ) * scalarMass x n)
  have hzero (n : ℕ) (hn : n < p) : f n = 0 := by simp [f,Nat.descFactorial_of_lt hn]
  calc
    (∑' n : ℕ, f n) = ∑' n : ℕ, f (n+p) := tsum_shift_zero f p hzero
    _ = ∑' n : ℕ, ENNReal.ofReal (x^p) * ENNReal.ofReal (scalarMass x n) := by
      apply tsum_congr
      intro n
      change ENNReal.ofReal (((n+p).descFactorial p : ℝ) * scalarMass x (n+p)) = _
      rw [factorial_shift,ENNReal.ofReal_mul (pow_nonneg hx p)]
    _ = _ := by rw [ENNReal.tsum_mul_left,scalarMass_sum x hx,mul_one]

theorem scalar_pgf (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    ∑' n : ℕ, ENNReal.ofReal (z^n * scalarMass x n) = ENNReal.ofReal (Real.exp ((z-1)*x)) := by
  have hh (n : ℕ) : z^n * scalarMass x n = Real.exp ((z-1)*x) * scalarMass (z*x) n := by
    unfold scalarMass
    rw [mul_pow,← mul_div_assoc,← mul_div_assoc]
    rw [show Real.exp ((z-1)*x) * (Real.exp (-(z*x)) * (z^n * x^n)) =
      Real.exp (-x) * (z^n * x^n) by rw [← mul_assoc,← Real.exp_add]; congr 2; ring]
    ring
  simp_rw [hh,ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [ENNReal.tsum_mul_left, scalarMass_sum (z*x) (mul_nonneg hz hx), mul_one]

#print axioms scalar_factorial_moment
#print axioms scalar_pgf
end OraclePoissonMoments

namespace OraclePoissonMoments

def pairKernel (a b : ℕ) (x : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (scalarMass x.1 a) * ENNReal.ofReal (scalarMass x.2 b)

theorem pairKernel_measurable (a b : ℕ) : Measurable (pairKernel a b) := by
  unfold pairKernel scalarMass
  fun_prop

def pairMass (μ : Measure (ℝ × ℝ)) (a b : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, pairKernel a b x ∂μ

theorem weighted_pair_transform (μ : Measure (ℝ × ℝ)) (w v : ℕ → ℝ≥0∞) :
    (∑' a : ℕ, ∑' b : ℕ, w a * v b * pairMass μ a b) =
    ∫⁻ x, (∑' a : ℕ, w a * ENNReal.ofReal (scalarMass x.1 a)) *
      (∑' b : ℕ, v b * ENNReal.ofReal (scalarMass x.2 b)) ∂μ := by
  have hf (a b : ℕ) : Measurable (fun x : ℝ × ℝ => w a * v b * pairKernel a b x) :=
    measurable_const.mul (pairKernel_measurable a b)
  have h1 (a b : ℕ) : w a * v b * pairMass μ a b =
      ∫⁻ x, w a * v b * pairKernel a b x ∂μ := by
    rw [pairMass,lintegral_const_mul _ (pairKernel_measurable a b)]
  simp_rw [h1,← lintegral_tsum (fun b => (hf _ b).aemeasurable)]
  rw [← lintegral_tsum (fun a => (Measurable.tsum (fun b => hf a b)).aemeasurable)]
  apply lintegral_congr
  intro x
  rw [← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro a
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro b
  unfold pairKernel
  ring

theorem factorial_pair_moment (μ : Measure (ℝ × ℝ)) (hpos : ∀ᵐ x ∂μ, 0 ≤ x.1 ∧ 0 ≤ x.2)
    (p q : ℕ) :
    (∑' a : ℕ, ∑' b : ℕ, ENNReal.ofReal (a.descFactorial p : ℝ) *
      ENNReal.ofReal (b.descFactorial q : ℝ) * pairMass μ a b) =
      ∫⁻ x, ENNReal.ofReal (x.1^p*x.2^q) ∂μ := by
  rw [weighted_pair_transform μ (fun a => ENNReal.ofReal (a.descFactorial p : ℝ))
    (fun b => ENNReal.ofReal (b.descFactorial q : ℝ))]
  apply lintegral_congr_ae
  filter_upwards [hpos] with x hx
  simp_rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (Nat.descFactorial _ _ : ℝ)),
    scalar_factorial_moment x.1 hx.1 p, scalar_factorial_moment x.2 hx.2 q]
  rw [ENNReal.ofReal_mul (pow_nonneg hx.1 p)]

theorem pair_pgf (μ : Measure (ℝ × ℝ)) (hpos : ∀ᵐ x ∂μ, 0 ≤ x.1 ∧ 0 ≤ x.2)
    (z y : ℝ) (hz : 0 ≤ z) (hy : 0 ≤ y) :
    (∑' a : ℕ, ∑' b : ℕ, ENNReal.ofReal (z^a) * ENNReal.ofReal (y^b) * pairMass μ a b) =
      ∫⁻ x, ENNReal.ofReal (Real.exp ((z-1)*x.1+(y-1)*x.2)) ∂μ := by
  rw [weighted_pair_transform μ (fun a => ENNReal.ofReal (z^a)) (fun b => ENNReal.ofReal (y^b))]
  apply lintegral_congr_ae
  filter_upwards [hpos] with x hx
  simp_rw [← ENNReal.ofReal_mul (pow_nonneg hz _), ← ENNReal.ofReal_mul (pow_nonneg hy _),
    scalar_pgf x.1 z hx.1 hz, scalar_pgf x.2 y hx.2 hy,Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]


theorem pairCounts_zero (a b : ℕ) : pairCounts a b 0 = a := by simp [pairCounts]
theorem pairCounts_one (a b : ℕ) : pairCounts a b 1 = b := by simp [pairCounts]

theorem pairMass_eq_realCountMass (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (M : ℝ)
    (hbox : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) M ×ˢ Icc (0 : ℝ) M)
    (a b : ℕ) : pairMass μ a b = ENNReal.ofReal (OracleBox.realCountMass μ (pairCounts a b)) := by
  let f : ℝ × ℝ → ℝ := fun x => scalarMass x.1 a * scalarMass x.2 b
  have hf : Continuous f := by unfold f scalarMass; fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) M ×ˢ Icc (0 : ℝ) M)).exists_bound_of_continuousOn hf.continuousOn
  have hi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C
    (hbox.mono fun x hx => hC x hx)
  have hnn : 0 ≤ᵐ[μ] f := hbox.mono fun x hx =>
    mul_nonneg (scalarMass_nonneg x.1 hx.1.1 _) (scalarMass_nonneg x.2 hx.2.1 _)
  have he : OracleBox.realCountMass μ (pairCounts a b) = ∫ x,f x ∂μ := by
    unfold OracleBox.realCountMass f scalarMass
    rw [pairCounts_zero,pairCounts_one]
  rw [he,ofReal_integral_eq_lintegral_ofReal hi hnn,pairMass]
  apply lintegral_congr_ae
  filter_upwards [hbox] with x hx
  unfold pairKernel f
  rw [ENNReal.ofReal_mul (scalarMass_nonneg x.1 hx.1.1 _)]

#print axioms weighted_pair_transform
#print axioms factorial_pair_moment
#print axioms pair_pgf
#print axioms pairMass_eq_realCountMass
end OraclePoissonMoments

namespace OracleTiltedPath
open OracleLaw OraclePhysical OracleAssembly OraclePoissonMoments
open MeasureTheory Set Filter NormedSpace
open scoped BigOperators ENNReal Matrix.Norms.Operator
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
noncomputable section
set_option linter.unusedSectionVars false

theorem generatorLatent_compact (Q1 Q2 : S → S → ℝ) (d1 d2 π : S → ℝ)
    (hQ1 : ∀ i j, i ≠ j → 0 ≤ Q1 i j) (hQ2 : ∀ i j, i ≠ j → 0 ≤ Q2 i j)
    (hr1 : ∀ i, ∑ j, Q1 i j = 0) (hr2 : ∀ i, ∑ j, Q2 i j = 0)
    (hd1 : ∀ i, 0 ≤ d1 i) (hd2 : ∀ i, 0 ≤ d2 i)
    (t1 t2 : ℝ) (ht1 : 0 < t1) (ht2 : 0 < t2) :
    let F := firstEnd (uniformizationTransition Q1) d1 π (uniformizationRate Q1) t1
    let G : S → Measure ℝ := fun j => rewardLaw (uniformizationTransition Q2) d2 j (uniformizationRate Q2) t2
    IsFiniteMeasure (twoBinLaw F G) ∧ ∃ M : ℝ,
      ∀ᵐ x ∂twoBinLaw F G, x ∈ Icc (0:ℝ) M ×ˢ Icc (0:ℝ) M := by
  dsimp only
  let P1 := uniformizationTransition Q1
  let P2 := uniformizationTransition Q2
  let L1 := uniformizationRate Q1
  let L2 := uniformizationRate Q2
  let F := firstEnd P1 d1 π L1 t1
  let G : S → Measure ℝ := fun j => rewardLaw P2 d2 j L2 t2
  obtain ⟨hl1,hp1,hrow1,_⟩ := canonical_uniformization_valid Q1 hQ1 hr1
  obtain ⟨hl2,hp2,hrow2,_⟩ := canonical_uniformization_valid Q2 hQ2 hr2
  have : ∀ i, IsFiniteMeasure (F i) := fun i => firstEnd_finite P1 d1 π i L1 t1 hl1.le ht1 hp1 hrow1
  have : ∀ i, IsFiniteMeasure (G i) := fun i => rewardLaw_finite P2 d2 i L2 t2 hl2.le ht2 hp2 hrow2
  refine ⟨twoBinLaw_finite F G,?_⟩
  let B := ∑ i : S, (d1 i+d2 i)
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => add_nonneg (hd1 i) (hd2 i)
  have hb (i : S) : d1 i + d2 i ≤ B :=
    Finset.single_le_sum (f := fun a : S => d1 a+d2 a) (fun a _ => add_nonneg (hd1 a) (hd2 a)) (Finset.mem_univ i)
  have hd1B (i : S) : d1 i ≤ B := le_trans (le_add_of_nonneg_right (hd2 i)) (hb i)
  have hd2B (i : S) : d2 i ≤ B := le_trans (le_add_of_nonneg_left (hd1 i)) (hb i)
  let M := max t1 t2 * B
  have h1M : t1*B ≤ M := mul_le_mul_of_nonneg_right (le_max_left _ _) hB
  have h2M : t2*B ≤ M := mul_le_mul_of_nonneg_right (le_max_right _ _) hB
  exact ⟨M, twoBinLaw_support_box F G M
    (fun i => support_of_larger _ h1M (firstEnd_support P1 d1 B hd1 hd1B π i L1 t1))
    (fun i => support_of_larger _ h2M (rewardLaw_support P2 d2 B hd2 hd2B i L2 t2))⟩

theorem actual_switch_pgf (Q1 Q2 : S → S → ℝ) (d1 d2 π : S → ℝ)
    (hQ1 : ∀ i j, i ≠ j → 0 ≤ Q1 i j) (hQ2 : ∀ i j, i ≠ j → 0 ≤ Q2 i j)
    (hr1 : ∀ i, ∑ j, Q1 i j = 0) (hr2 : ∀ i, ∑ j, Q2 i j = 0)
    (hd1 : ∀ i, 0 ≤ d1 i) (hd2 : ∀ i, 0 ≤ d2 i) (hπ : ∀ i, 0 ≤ π i)
    (t1 t2 z y : ℝ) (ht1 : 0 < t1) (ht2 : 0 < t2) (hz : 0 ≤ z) (hy : 0 ≤ y) :
    let F := firstEnd (uniformizationTransition Q1) d1 π (uniformizationRate Q1) t1
    let G : S → Measure ℝ := fun j => rewardLaw (uniformizationTransition Q2) d2 j (uniformizationRate Q2) t2
    (∑' a : ℕ, ∑' b : ℕ, ENNReal.ofReal (z^a) * ENNReal.ofReal (y^b) *
      ENNReal.ofReal (OracleBox.realCountMass (twoBinLaw F G) (pairCounts a b))) =
      ENNReal.ofReal (jointScalarMgf Q1 Q2 d1 d2 π t1 t2 (z-1) (y-1)) := by
  dsimp only
  let F := firstEnd (uniformizationTransition Q1) d1 π (uniformizationRate Q1) t1
  let G : S → Measure ℝ := fun j => rewardLaw (uniformizationTransition Q2) d2 j (uniformizationRate Q2) t2
  let μ := twoBinLaw F G
  change (∑' a : ℕ, ∑' b : ℕ, ENNReal.ofReal (z^a) * ENNReal.ofReal (y^b) *
      ENNReal.ofReal (OracleBox.realCountMass μ (pairCounts a b))) = _
  obtain ⟨hf, M, hbox⟩ := generatorLatent_compact Q1 Q2 d1 d2 π hQ1 hQ2 hr1 hr2 hd1 hd2 t1 t2 ht1 ht2
  let : IsFiniteMeasure μ := hf
  have hpos : ∀ᵐ x ∂μ, 0 ≤ x.1 ∧ 0 ≤ x.2 := hbox.mono fun x hx => ⟨hx.1.1,hx.2.1⟩
  simp_rw [← pairMass_eq_realCountMass μ M hbox]
  rw [pair_pgf μ hpos z y hz hy]
  have hr := actual_switch_mgf_real Q1 Q2 d1 d2 π hQ1 hQ2 hr1 hr2 hd1 hd2 hπ t1 t2 (z-1) (y-1) ht1 ht2
  let f : ℝ × ℝ → ℝ := fun x => Real.exp ((z-1)*x.1+(y-1)*x.2)
  have hcont : Continuous f := by unfold f; fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact
    (Icc (0:ℝ) M ×ˢ Icc (0:ℝ) M)).exists_bound_of_continuousOn hcont.continuousOn
  have hi : Integrable f μ := Integrable.of_bound hcont.aestronglyMeasurable C (hbox.mono fun x hx => hC x hx)
  have hn : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall fun x => (Real.exp_pos _).le
  change (∫⁻ x,ENNReal.ofReal (f x) ∂μ) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  exact congrArg ENNReal.ofReal hr

#print axioms generatorLatent_compact
#print axioms actual_switch_pgf
end
end OracleTiltedPath


namespace OracleSpectral
open Matrix NormedSpace
open scoped Matrix.Norms.Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable section

theorem real_matrix_exp_map (A : Matrix ι ι ℝ) :
    (NormedSpace.exp A).map Complex.ofReal = NormedSpace.exp (A.map Complex.ofReal) := by
  let f : Matrix ι ι ℝ →+* Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix
  have hc : Continuous f := by
    apply continuous_matrix
    intro i j
    exact Complex.continuous_ofReal.comp (continuous_apply j |>.comp (continuous_apply i))
  exact NormedSpace.map_exp f hc A

theorem real_pairExpRead_map (α : ι → ℝ) (A B : Matrix ι ι ℝ) :
    pairExpRead (fun i => (α i : ℂ)) (A.map Complex.ofReal) (B.map Complex.ofReal) =
      ((∑ i, ∑ j, α i * (NormedSpace.exp A * NormedSpace.exp B) i j : ℝ) : ℂ) := by
  unfold pairExpRead
  rw [← real_matrix_exp_map,← real_matrix_exp_map]
  have hm : ((NormedSpace.exp A : Matrix ι ι ℝ) * NormedSpace.exp B).map Complex.ofReal =
      (NormedSpace.exp A).map Complex.ofReal * (NormedSpace.exp B).map Complex.ofReal :=
    Matrix.map_mul (f := Complex.ofRealHom)
  rw [← hm]
  simp [matrixRead]

#print axioms real_matrix_exp_map
#print axioms real_pairExpRead_map
end
end OracleSpectral

namespace OracleTiltedPath
open OracleSpectral NormedSpace Matrix
open scoped Matrix.Norms.Operator BigOperators
variable {S : Type*} [Fintype S] [DecidableEq S]
noncomputable section
set_option linter.unusedSectionVars false

theorem jointScalarMgf_eq_read (Q1 Q2 : S → S → ℝ) (d1 d2 π : S → ℝ)
    (t1 t2 u v : ℝ) :
    jointScalarMgf Q1 Q2 d1 d2 π t1 t2 u v =
      ∑ i, ∑ k, π i * (generatorTiltMatrix Q1 d1 t1 u * generatorTiltMatrix Q2 d2 t2 v) i k := by
  unfold jointScalarMgf
  let E := generatorTiltMatrix Q1 d1 t1 u
  let F := generatorTiltMatrix Q2 d2 t2 v
  change (∑ j, (∑ i, π i * E i j) * ∑ k, F j k) =
      ∑ i, ∑ k, π i * (E * F) i k
  calc
    _ = ∑ j, ∑ i, ∑ k, π i * E i j * F j k := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, π i * E i j * F j k := Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ j, π i * E i j * F j k := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      simp only [Matrix.mul_apply,Finset.mul_sum,mul_assoc]

def pencilFirst (Q : S → S → ℝ) (d : S → ℝ) (t h c : ℝ) (u : ℂ) : Matrix S S ℂ :=
  ((t • (Matrix.of Q + c • Matrix.diagonal d : Matrix S S ℝ)).map Complex.ofReal) +
    u • ((t • (h • Matrix.diagonal d : Matrix S S ℝ)).map Complex.ofReal)

theorem pencilFirst_real (Q : S → S → ℝ) (d : S → ℝ) (t h c x : ℝ) :
    pencilFirst Q d t h c (x : ℂ) =
      (t • (Matrix.of Q + (c+x*h) • Matrix.diagonal d : Matrix S S ℝ)).map Complex.ofReal := by
  ext i j
  by_cases hij : i=j
  · subst j
    simp [pencilFirst, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp [pencilFirst, Matrix.add_apply, Matrix.smul_apply, hij]

theorem complex_read_real_ray (Q1 Q2 : S → S → ℝ) (d1 d2 π : S → ℝ)
    (t1 t2 h1 h2 c1 c2 x : ℝ) :
    pairExpRead (fun i => (π i : ℂ)) (pencilFirst Q1 d1 t1 h1 c1 x)
      (pencilFirst Q2 d2 t2 h2 c2 x) =
      (jointScalarMgf Q1 Q2 d1 d2 π t1 t2 (c1+x*h1) (c2+x*h2) : ℂ) := by
  rw [pencilFirst_real,pencilFirst_real,real_pairExpRead_map,jointScalarMgf_eq_read]
  rfl

theorem complex_read_ray_analytic (Q1 Q2 : S → S → ℝ) (d1 d2 π : S → ℝ)
    (t1 t2 h1 h2 c1 c2 : ℝ) (z : ℂ) :
    AnalyticAt ℂ (fun u : ℂ => pairExpRead (fun i => (π i : ℂ))
      (pencilFirst Q1 d1 t1 h1 c1 u) (pencilFirst Q2 d2 t2 h2 c2 u)) z := by
  unfold pencilFirst
  exact pairExpRead_analytic _ _ _ _ _ _

#print axioms jointScalarMgf_eq_read
#print axioms pencilFirst_real
#print axioms complex_read_real_ray
#print axioms complex_read_ray_analytic
end
end OracleTiltedPath

namespace OraclePoissonMoments
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section

def realPairMass (μ : Measure (ℝ × ℝ)) (k : ℕ × ℕ) : ℝ :=
  (pairMass μ k.1 k.2).toReal

theorem pairMass_tsum (μ : Measure (ℝ × ℝ)) (hpos : ∀ᵐ x ∂μ, 0 ≤ x.1 ∧ 0 ≤ x.2) :
    ∑' k : ℕ × ℕ, pairMass μ k.1 k.2 = μ Set.univ := by
  rw [tsum_prod']
  have h := pair_pgf μ hpos 1 1 (by norm_num) (by norm_num)
  simpa using h

theorem realPairMass_summable (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 ≤ x.1 ∧ 0 ≤ x.2) :
    Summable (realPairMass μ) := by
  exact ENNReal.summable_toReal (by rw [pairMass_tsum μ hpos]; exact measure_ne_top _ _)

theorem pairMass_finite (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 ≤ x.1 ∧ 0 ≤ x.2) (k : ℕ × ℕ) :
    pairMass μ k.1 k.2 ≠ ⊤ := by
  have h := le_tsum (fun k : ℕ × ℕ => pairMass μ k.1 k.2) k
  rw [pairMass_tsum μ hpos] at h
  exact ne_top_of_le_ne_top (measure_ne_top _ _) h

theorem realPairMass_eq_count (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (M : ℝ)
    (hbox : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) M ×ˢ Icc (0:ℝ) M) (k : ℕ × ℕ) :
    realPairMass μ k = OracleBox.realCountMass μ (pairCounts k.1 k.2) := by
  unfold realPairMass
  rw [pairMass_eq_realCountMass μ M hbox, ENNReal.toReal_ofReal]
  unfold OracleBox.realCountMass
  apply integral_nonneg_of_ae
  filter_upwards [hbox] with x hx
  rw [pairCounts_zero,pairCounts_one]
  exact mul_nonneg (scalarMass_nonneg x.1 hx.1.1 _) (scalarMass_nonneg x.2 hx.2.1 _)

theorem realPairMass_pgf (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 ≤ x.1 ∧ 0 ≤ x.2)
    (z y : ℝ) (hz : 0 ≤ z) (hy : 0 ≤ y)
    :
    (∑' k : ℕ × ℕ, realPairMass μ k * z^k.1*y^k.2) =
      (∫⁻ x, ENNReal.ofReal (Real.exp ((z-1)*x.1+(y-1)*x.2)) ∂μ).toReal := by
  have h := pair_pgf μ hpos z y hz hy
  rw [← tsum_prod] at h
  have hn (k : ℕ × ℕ) : ENNReal.ofReal (z^k.1) * ENNReal.ofReal (y^k.2) *
      pairMass μ k.1 k.2 ≠ ⊤ := by
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (pairMass_finite μ hpos k)
  have ht := congrArg ENNReal.toReal h
  rw [ENNReal.tsum_toReal_eq hn] at ht
  convert ht using 1
  apply tsum_congr
  intro k
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hz _),
    ENNReal.toReal_ofReal (pow_nonneg hy _)]
  unfold realPairMass
  ring

#print axioms pairMass_tsum
#print axioms realPairMass_summable
#print axioms pairMass_finite
#print axioms realPairMass_eq_count
#print axioms realPairMass_pgf
end
end OraclePoissonMoments


namespace OracleCountTail
open scoped BigOperators
open Filter
set_option maxHeartbeats 0

theorem ray_bound (c : ℕ × ℕ → ℝ) (hc : Summable fun k => |c k|)
    (M : ℕ) (hzero : ∀ k, k.1+k.2 ≤ M → c k = 0)
    (z w : ℝ) (hz : 0 ≤ z) (hw : 0 ≤ w) (r : ℝ)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hzr : z ≤ r) (hwr : w ≤ r) :
    |∑' k : ℕ × ℕ, c k * z^k.1 * w^k.2| ≤
      (∑' k : ℕ × ℕ, |c k|) * r^(M+1) := by
  have hb (k : ℕ × ℕ) : |c k * z^k.1*w^k.2| ≤ |c k| * r^(M+1) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hz _),abs_of_nonneg (pow_nonneg hw _)]
    by_cases h : k.1+k.2 ≤ M
    · simp [hzero k h]
    · calc
        |c k| * z^k.1 * w^k.2 ≤ |c k| * r^k.1 * r^k.2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hzr _) (abs_nonneg _))
            (pow_le_pow_left₀ hw hwr _) (pow_nonneg hw _) (mul_nonneg (abs_nonneg _) (pow_nonneg hr _))
        _ = |c k| * r^(k.1+k.2) := by rw [pow_add,mul_assoc]
        _ ≤ |c k| * r^(M+1) := by
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr1 (by omega)) (abs_nonneg _)
  have hs : Summable (fun k : ℕ × ℕ => |c k| * r^(M+1)) := hc.mul_right _
  have hf : Summable (fun k : ℕ × ℕ => |c k * z^k.1 * w^k.2|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb hs
  calc
    |∑' k : ℕ × ℕ, c k*z^k.1*w^k.2| ≤ ∑' k : ℕ × ℕ, |c k*z^k.1*w^k.2| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (show Summable (fun k : ℕ × ℕ => ‖c k*z^k.1*w^k.2‖) by simpa only [Real.norm_eq_abs] using hf)
    _ ≤ ∑' k : ℕ × ℕ, |c k| * r^(M+1) :=
      Summable.tsum_le_tsum hb hf hs
    _ = _ := tsum_mul_right

#print axioms ray_bound
end OracleCountTail

namespace OracleCountTail
open Filter Asymptotics
open scoped Topology

theorem analytic_order_of_ray {ι : Type*} {l : Filter ι} [NeBot l]
    (u : ι → ℂ) (hu : Tendsto u l (𝓝 0)) (hune : ∀ᶠ i in l, u i ≠ 0)
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (n : ℕ)
    (hb : (fun i => f (u i)) =O[l] (fun i => u i ^ n)) :
    (n : ℕ∞) ≤ analyticOrderAt f 0 := by
  by_contra! hn
  have hnt : analyticOrderAt f 0 ≠ ⊤ := ne_top_of_lt hn
  let k := (analyticOrderAt f 0).toNat
  have hk : (k : ℕ∞) = analyticOrderAt f 0 := ENat.natCast_toNat hnt
  have hkn : k < n := by exact_mod_cast (hk ▸ hn)
  obtain ⟨g,hg,hg0,hfg⟩ := hf.analyticOrderAt_eq_natCast.mp hk.symm
  have hqO : (fun _ : ι => (1 : ℂ)) =O[l] (fun i => g (u i)) :=
    ((hg.continuousAt.isTheta hg0).symm.isBigO).comp_tendsto hu
  have hpow : (fun i => u i ^ k) =O[l] (fun i => f (u i)) := by
    have hprod := (isBigO_refl (fun i => u i ^ k) l).mul hqO
    exact hprod.congr' (by simp) (by
      filter_upwards [hu.eventually hfg] with i hi
      simpa [smul_eq_mul] using hi.symm)
  have hlo : (fun i => u i ^ n) =o[l] (fun i => u i ^ k) :=
    (isLittleO_pow_pow hkn).comp_tendsto hu
  have hself := (hpow.trans hb).trans_isLittleO hlo
  have hh := (isLittleO_iff_nat_mul_le.mp hself) 2
  have hfalse : ∀ᶠ i in l, False := by
    filter_upwards [hh,hune] with i h1 h2
    have hpos : 0 < ‖u i ^ k‖ := norm_pos_iff.mpr (pow_ne_zero _ h2)
    norm_num at h1
    rw [norm_pow] at hpos
    linarith
  exact (Filter.neBot_iff.mp inferInstance) (by simpa using hfalse)

#print axioms analytic_order_of_ray
end OracleCountTail

namespace OracleCountTail
open Filter Asymptotics
open scoped Topology

theorem count_ray_order (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
    (c : ℕ × ℕ → ℝ) (hc : Summable fun k => |c k|)
    (M : ℕ) (hzero : ∀ k, k.1+k.2 ≤ M → c k = 0)
    (h1 h2 : ℝ) (h1p : 0 ≤ h1) (h2p : 0 ≤ h2)
    (he : ∀ x : ℝ, 0 < x → x ≤ 1/(1+h1+h2) →
      f (x : ℂ) = ((∑' k : ℕ × ℕ, c k*(h1*x)^k.1*(h2*x)^k.2 : ℝ) : ℂ)) :
    ((M+1 : ℕ) : ℕ∞) ≤ analyticOrderAt f 0 := by
  let l := 𝓝[>] (0 : ℝ)
  have hne : NeBot l := nhdsGT_neBot 0
  let u : ℝ → ℂ := fun x => (x : ℂ)
  have hu : Tendsto u l (𝓝 0) := by
    exact (Complex.continuous_ofReal.continuousAt : ContinuousAt u 0).tendsto.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ x in l, 0 < x := self_mem_nhdsWithin
  have hune : ∀ᶠ x in l, u x ≠ 0 := hp.mono fun x hx => by change (x : ℂ) ≠ 0; exact_mod_cast hx.ne'
  let H := 1+h1+h2
  have hH : 0 < H := by unfold H; linarith
  have hxsmall : ∀ᶠ x in l, x < 1/H :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (one_div_pos.mpr hH))
  have hb : (fun x => f (u x)) =O[l] (fun x => u x ^ (M+1)) := by
    refine Asymptotics.IsBigO.of_bound ((∑' k : ℕ × ℕ, |c k|) * H^(M+1)) ?_
    filter_upwards [hp,hxsmall] with x hx hxs
    have hxp : 0 ≤ x := hx.le
    have hr : 0 ≤ H*x := mul_nonneg hH.le hxp
    have hr1 : H*x ≤ 1 := by
      have hh := (lt_div_iff₀ hH).mp hxs
      nlinarith
    have hz : h1*x ≤ H*x := mul_le_mul_of_nonneg_right (by unfold H; linarith) hxp
    have hw : h2*x ≤ H*x := mul_le_mul_of_nonneg_right (by unfold H; linarith) hxp
    have hbound := ray_bound c hc M hzero (h1*x) (h2*x) (mul_nonneg h1p hxp)
      (mul_nonneg h2p hxp) (H*x) hr hr1 hz hw
    rw [he x hx hxs.le]
    simpa [u,Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg hxp, norm_pow,mul_pow,mul_assoc]
      using hbound
  exact analytic_order_of_ray u hu hune f hf (M+1) hb

#print axioms count_ray_order
end OracleCountTail

namespace OracleActualRay
set_option linter.unusedSectionVars false
open OracleLaw OraclePhysical OracleAssembly OracleTiltedPath OraclePoissonMoments
open MeasureTheory Set Filter NormedSpace
open scoped BigOperators ENNReal Matrix.Norms.Operator Topology
noncomputable section

structure Model (S : Type*) [Fintype S] where
  Q1 : S → S → ℝ
  Q2 : S → S → ℝ
  d1 : S → ℝ
  d2 : S → ℝ
  π : S → ℝ
  t1 : ℝ
  t2 : ℝ
  hQ1 : ∀ i j, i ≠ j → 0 ≤ Q1 i j
  hQ2 : ∀ i j, i ≠ j → 0 ≤ Q2 i j
  hr1 : ∀ i, ∑ j, Q1 i j = 0
  hr2 : ∀ i, ∑ j, Q2 i j = 0
  hd1 : ∀ i, 0 ≤ d1 i
  hd2 : ∀ i, 0 ≤ d2 i
  hπ : ∀ i, 0 ≤ π i
  ht1 : 0 < t1
  ht2 : 0 < t2

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
variable {T : Type*} [Fintype T] [DecidableEq T] [MeasurableSpace T] [MeasurableSingletonClass T]

def latent (m : Model S) : Measure (ℝ × ℝ) :=
  twoBinLaw (firstEnd (uniformizationTransition m.Q1) m.d1 m.π (uniformizationRate m.Q1) m.t1)
    (fun j => rewardLaw (uniformizationTransition m.Q2) m.d2 j (uniformizationRate m.Q2) m.t2)

theorem latent_compact (m : Model S) :
    IsFiniteMeasure (latent m) ∧ ∃ M : ℝ, ∀ᵐ x ∂latent m, x ∈ Icc (0:ℝ) M ×ˢ Icc (0:ℝ) M :=
  generatorLatent_compact m.Q1 m.Q2 m.d1 m.d2 m.π m.hQ1 m.hQ2 m.hr1 m.hr2 m.hd1 m.hd2
    m.t1 m.t2 m.ht1 m.ht2

instance latent_finite (m : Model S) : IsFiniteMeasure (latent m) := (latent_compact m).1

theorem latent_nonneg (m : Model S) : ∀ᵐ x ∂latent m, 0 ≤ x.1 ∧ 0 ≤ x.2 := by
  obtain ⟨M,h⟩ := (latent_compact m).2
  exact h.mono fun x hx => ⟨hx.1.1,hx.2.1⟩

def countCoeff (m : Model S) (k : ℕ × ℕ) : ℝ := OracleBox.realCountMass (latent m) (pairCounts k.1 k.2)

theorem countCoeff_eq (m : Model S) : countCoeff m = realPairMass (latent m) := by
  funext k
  obtain ⟨M,h⟩ := (latent_compact m).2
  exact (realPairMass_eq_count (latent m) M h k).symm

theorem countCoeff_summable (m : Model S) : Summable (countCoeff m) := by
  rw [countCoeff_eq]
  exact realPairMass_summable _ (latent_nonneg m)

theorem countCoeff_nonneg (m : Model S) (k : ℕ × ℕ) : 0 ≤ countCoeff m k := by
  rw [countCoeff_eq]
  exact ENNReal.toReal_nonneg

def complexPgf (m : Model S) (h1 h2 : ℝ) (z : ℂ) : ℂ :=
  OracleSpectral.pairExpRead (fun i => (m.π i : ℂ))
    (pencilFirst m.Q1 m.d1 m.t1 h1 (-1) z)
    (pencilFirst m.Q2 m.d2 m.t2 h2 (-1) z)

theorem complexPgf_analytic (m : Model S) (h1 h2 : ℝ) (z : ℂ) :
    AnalyticAt ℂ (complexPgf m h1 h2) z :=
  complex_read_ray_analytic m.Q1 m.Q2 m.d1 m.d2 m.π m.t1 m.t2 h1 h2 (-1) (-1) z

theorem complexPgf_real (m : Model S) (h1 h2 x : ℝ)
    (h1p : 0 ≤ h1) (h2p : 0 ≤ h2) (hxp : 0 ≤ x) :
    complexPgf m h1 h2 (x : ℂ) =
      ((∑' k : ℕ × ℕ, countCoeff m k * (h1*x)^k.1*(h2*x)^k.2 : ℝ) : ℂ) := by
  unfold complexPgf
  rw [complex_read_real_ray,countCoeff_eq,
    realPairMass_pgf (latent m) (latent_nonneg m) _ _ (mul_nonneg h1p hxp) (mul_nonneg h2p hxp)]
  have hr := actual_switch_mgf m.Q1 m.Q2 m.d1 m.d2 m.π m.hQ1 m.hQ2 m.hr1 m.hr2
    m.t1 m.t2 (h1*x-1) (h2*x-1) m.ht1 m.ht2
  change (∫⁻ y, ENNReal.ofReal (Real.exp ((h1*x-1)*y.1+(h2*x-1)*y.2)) ∂latent m) = _ at hr
  have he1 (i j : S) := generatorTilt_nonneg m.Q1 m.d1 i j m.t1 (h1*x-1) m.hQ1 m.hr1 m.ht1
  have he2 (j k : S) := generatorTilt_nonneg m.Q2 m.d2 j k m.t2 (h2*x-1) m.hQ2 m.hr2 m.ht2
  have hnF (j : S) : 0 ≤ ∑ i, m.π i * generatorTiltMatrix m.Q1 m.d1 m.t1 (h1*x-1) i j :=
    Finset.sum_nonneg fun i _ => mul_nonneg (m.hπ i) (he1 i j)
  have hnG (j : S) : 0 ≤ ∑ k, generatorTiltMatrix m.Q2 m.d2 m.t2 (h2*x-1) j k :=
    Finset.sum_nonneg fun k _ => he2 j k
  have hnS : 0 ≤ jointScalarMgf m.Q1 m.Q2 m.d1 m.d2 m.π m.t1 m.t2 (h1*x-1) (h2*x-1) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hnF j) (hnG j)
  have hF (j : S) : (∑ i, ENNReal.ofReal (m.π i) * ENNReal.ofReal (generatorTiltMatrix m.Q1 m.d1 m.t1 (h1*x-1) i j)) =
      ENNReal.ofReal (∑ i, m.π i * generatorTiltMatrix m.Q1 m.d1 m.t1 (h1*x-1) i j) := by
    simp_rw [← ENNReal.ofReal_mul (m.hπ _)]
    symm
    exact ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (m.hπ i) (he1 i j))
  have hG (j : S) : (∑ k, ENNReal.ofReal (generatorTiltMatrix m.Q2 m.d2 m.t2 (h2*x-1) j k)) =
      ENNReal.ofReal (∑ k, generatorTiltMatrix m.Q2 m.d2 m.t2 (h2*x-1) j k) :=
    (ENNReal.ofReal_sum_of_nonneg (fun k _ => he2 j k)).symm
  simp_rw [hF,hG,← ENNReal.ofReal_mul (hnF _)] at hr
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hnF j) (hnG j))] at hr
  change (∫⁻ y, ENNReal.ofReal (Real.exp ((h1*x-1)*y.1+(h2*x-1)*y.2)) ∂latent m) =
    ENNReal.ofReal (jointScalarMgf m.Q1 m.Q2 m.d1 m.d2 m.π m.t1 m.t2 (h1*x-1) (h2*x-1)) at hr
  rw [hr,ENNReal.toReal_ofReal hnS]
  rw [show -1+x*h1 = h1*x-1 by ring, show -1+x*h2 = h2*x-1 by ring]

theorem actual_finite_count_order (m : Model S) (m' : Model T)
    (M : ℕ) (h : ∀ k : ℕ × ℕ, k.1+k.2 ≤ M → countCoeff m k = countCoeff m' k)
    (h1 h2 : ℝ) (h1p : 0 ≤ h1) (h2p : 0 ≤ h2) :
    ((M+1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z => complexPgf m h1 h2 z - complexPgf m' h1 h2 z) 0 := by
  let c : ℕ × ℕ → ℝ := fun k => countCoeff m k - countCoeff m' k
  have hc : Summable (fun k => |c k|) := Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun k => by
      dsimp [c]
      calc
        |countCoeff m k-countCoeff m' k| ≤ |countCoeff m k|+|countCoeff m' k| := abs_sub _ _
        _ = _ := by rw [abs_of_nonneg (countCoeff_nonneg m k),abs_of_nonneg (countCoeff_nonneg m' k)])
    ((countCoeff_summable m).add (countCoeff_summable m'))
  apply OracleCountTail.count_ray_order _ ((complexPgf_analytic m h1 h2 0).sub (complexPgf_analytic m' h1 h2 0))
    c hc M (fun k hk => sub_eq_zero.mpr (h k hk)) h1 h2 h1p h2p
  intro x hx hxs
  change complexPgf m h1 h2 (x:ℂ) - complexPgf m' h1 h2 (x:ℂ) = _
  rw [complexPgf_real m h1 h2 x h1p h2p hx.le, complexPgf_real m' h1 h2 x h1p h2p hx.le]
  have hH : 0 < 1+h1+h2 := by linarith
  have h1x : h1*x ≤ 1 := by nlinarith [(le_div_iff₀ hH).mp hxs]
  have h2x : h2*x ≤ 1 := by nlinarith [(le_div_iff₀ hH).mp hxs]
  have hsum (m : Model S) : Summable (fun k : ℕ × ℕ => countCoeff m k * (h1*x)^k.1*(h2*x)^k.2) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (mul_nonneg (countCoeff_nonneg m k) (pow_nonneg (mul_nonneg h1p hx.le) _))
      (pow_nonneg (mul_nonneg h2p hx.le) _))
      (fun k => by
        have hA := pow_le_one₀ (mul_nonneg h1p hx.le) h1x (n := k.1)
        have hB := pow_le_one₀ (mul_nonneg h2p hx.le) h2x (n := k.2)
        nlinarith [mul_nonneg (countCoeff_nonneg m k) (sub_nonneg.mpr hA),
          mul_nonneg (mul_nonneg (countCoeff_nonneg m k) (pow_nonneg (mul_nonneg h1p hx.le) k.1)) (sub_nonneg.mpr hB)])
      (countCoeff_summable m)
  have hsum' : Summable (fun k : ℕ × ℕ => countCoeff m' k * (h1*x)^k.1*(h2*x)^k.2) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (mul_nonneg (countCoeff_nonneg m' k) (pow_nonneg (mul_nonneg h1p hx.le) _))
      (pow_nonneg (mul_nonneg h2p hx.le) _))
      (fun k => by
        have hA := pow_le_one₀ (mul_nonneg h1p hx.le) h1x (n := k.1)
        have hB := pow_le_one₀ (mul_nonneg h2p hx.le) h2x (n := k.2)
        nlinarith [mul_nonneg (countCoeff_nonneg m' k) (sub_nonneg.mpr hA),
          mul_nonneg (mul_nonneg (countCoeff_nonneg m' k) (pow_nonneg (mul_nonneg h1p hx.le) k.1)) (sub_nonneg.mpr hB)])
      (countCoeff_summable m')
  rw [← Complex.ofReal_sub,← (hsum m).tsum_sub hsum']
  congr 1
  apply tsum_congr
  intro k
  unfold c
  ring

#print axioms latent_compact
#print axioms countCoeff_summable
#print axioms complexPgf_real
#print axioms complexPgf_analytic
#print axioms actual_finite_count_order
end
end OracleActualRay




namespace OracleObservationUniqueness
open Polynomial Filter
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 0

def slice (c : ℕ × ℕ → ℝ) (d : ℕ) : ℝ[X] :=
  ∑ a ∈ Finset.range (d+1), Polynomial.monomial a (c (a,d-a))

theorem slice_coeff (c : ℕ × ℕ → ℝ) (d a : ℕ) (ha : a ≤ d) :
    (slice c d).coeff a = c (a,d-a) := by
  classical
  rw [slice, Polynomial.finsetSum_coeff]
  simp [Finsupp.single_apply, ha]

def diagonal (d : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (d+1)).image (fun a => (a,d-a))

theorem mem_diagonal (d : ℕ) (k : ℕ × ℕ) :
    k ∈ diagonal d ↔ k.1+k.2=d := by
  classical
  simp only [diagonal, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨a,ha,hak⟩
    have h1 : a = k.1 := congrArg Prod.fst hak
    have h2 : d-a = k.2 := congrArg Prod.snd hak
    omega
  · intro h
    refine ⟨k.1, by omega, ?_⟩
    apply Prod.ext
    · rfl
    · dsimp
      omega

theorem diagonal_sum (c : ℕ × ℕ → ℝ) (d : ℕ) (h x : ℝ) :
    (∑ k ∈ diagonal d, c k * (h*x)^k.1 * x^k.2) =
      (slice c d).eval h * x^d := by
  classical
  unfold diagonal slice
  rw [Finset.sum_image (by intro a ha b hb hab; exact congrArg Prod.fst hab)]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  have he : a+(d-a)=d := by
    simp only [Finset.mem_range] at ha
    omega
  calc
    _ = (c (a,d-a) * h^a) * (x^a * x^(d-a)) := by rw [mul_pow]; ring
    _ = _ := by rw [← pow_add, he]

theorem tail_bound_from_lower_zero (c : ℕ × ℕ → ℝ) (hc : Summable fun k => |c k|)
    (d : ℕ) (hlower : ∀ k, k.1+k.2<d → c k=0)
    (h : ℝ) (hh : 0<h) (x : ℝ) (hx : 0<x) (hxs : x ≤ 1/(1+h))
    (hz : (∑' k : ℕ × ℕ, c k*(h*x)^k.1*x^k.2) = 0) :
    |(slice c d).eval h| ≤
      (∑' k : ℕ × ℕ, |if k.1+k.2=d then (0:ℝ) else c k|) * (1+h)^(d+1) * x := by
  classical
  let tail : ℕ × ℕ → ℝ := fun k => if k.1+k.2=d then 0 else c k
  let head : ℕ × ℕ → ℝ := fun k => if k.1+k.2=d then c k else 0
  let w : (ℕ × ℕ → ℝ) → ℕ × ℕ → ℝ := fun a k => a k*(h*x)^k.1*x^k.2
  have htail : Summable fun k => |tail k| := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) hc
    by_cases hk : k.1+k.2=d <;> simp [tail,hk]
  have htailzero : ∀ k, k.1+k.2≤d → tail k=0 := by
    intro k hk
    by_cases he : k.1+k.2=d
    · simp [tail,he]
    · simp [tail,he,hlower k (by omega)]
  have hR : 0≤1+h := by linarith
  have hRmul : (1+h)*x≤1 := by
    have h' := (le_div_iff₀ (show 0<1+h by linarith)).mp hxs
    nlinarith
  have hzx : h*x≤(1+h)*x := by nlinarith
  have hwx : x≤(1+h)*x := by nlinarith
  have hwTail : Summable (w tail) := by
    apply Summable.of_norm_bounded htail
    intro k
    change ‖tail k*(h*x)^k.1*x^k.2‖ ≤ |tail k|
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg (mul_nonneg hh.le hx.le) _),
      abs_of_nonneg (pow_nonneg hx.le _)]
    have hz1 : h*x≤1 := hzx.trans hRmul
    have hx1 : x≤1 := hwx.trans hRmul
    calc
      |tail k| * (h*x)^k.1 * x^k.2 ≤ |tail k| * 1 * 1 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ (mul_nonneg hh.le hx.le) hz1) (abs_nonneg _))
          (pow_le_one₀ hx.le hx1) (pow_nonneg hx.le _) (by positivity)
      _ = _ := by ring
  have hheadzero (k : ℕ×ℕ) (hk : k ∉ diagonal d) : w head k = 0 := by
    have hn : ¬ k.1+k.2=d := by simpa only [mem_diagonal] using hk
    simp [w,head,hn]
  have hwHead : Summable (w head) := summable_of_ne_finset_zero hheadzero
  have hheadsum : (∑' k, w head k) = (slice c d).eval h * x^d := by
    rw [tsum_eq_sum hheadzero, ← diagonal_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hh' := (mem_diagonal d k).mp hk
    simp [head,w,hh']
  have hsplit : (fun k => c k*(h*x)^k.1*x^k.2) = fun k => w head k + w tail k := by
    funext k
    by_cases hk : k.1+k.2=d <;> simp [w,head,tail,hk]
  rw [hsplit, hwHead.tsum_add hwTail, hheadsum] at hz
  have hb := OracleCountTail.ray_bound tail htail d htailzero (h*x) x
    (mul_nonneg hh.le hx.le) hx.le ((1+h)*x) (mul_nonneg hR hx.le) hRmul hzx hwx
  change |∑' k, w tail k| ≤ _ at hb
  have hneg : (∑' k, w tail k) = -((slice c d).eval h*x^d) := by linarith
  rw [hneg, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg hx.le _), mul_pow, pow_succ' x d] at hb
  apply le_of_mul_le_mul_right _ (pow_pos hx d)
  simpa only [tail,mul_assoc,mul_comm,mul_left_comm] using hb

theorem coefficients_of_positive_rays (c : ℕ × ℕ → ℝ) (hc : Summable fun k => |c k|)
    (hz : ∀ h : ℝ, 0<h → ∀ x : ℝ, 0<x → x≤1/(1+h) →
      (∑' k : ℕ × ℕ, c k*(h*x)^k.1*x^k.2)=0) :
    ∀ k, c k=0 := by
  have hdegree (d : ℕ) : ∀ k : ℕ×ℕ, k.1+k.2=d → c k=0 := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      have hlower : ∀ k : ℕ×ℕ, k.1+k.2<d → c k=0 :=
        fun k hk => ih _ hk k rfl
      have heval (h : ℝ) (hh : 0<h) : (slice c d).eval h=0 := by
        let l := 𝓝[>] (0:ℝ)
        have hne : NeBot l := nhdsGT_neBot _
        let C := (∑' k : ℕ×ℕ, |if k.1+k.2=d then (0:ℝ) else c k|)*(1+h)^(d+1)
        have hpos : ∀ᶠ x in l, 0<x := self_mem_nhdsWithin
        have hsmall : ∀ᶠ x in l, x≤1/(1+h) :=
          mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (one_div_pos.mpr (by linarith : 0<1+h)))
        have hb : ∀ᶠ x in l, |(slice c d).eval h|≤C*x := by
          filter_upwards [hpos,hsmall] with x hx hxs
          exact tail_bound_from_lower_zero c hc d hlower h hh x hx hxs (hz h hh x hx hxs)
        have ht : Tendsto (fun x : ℝ => C*x) l (𝓝 0) := by
          have hid : Tendsto (fun x : ℝ => x) l (𝓝 0) :=
            continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          simpa using (tendsto_const_nhds.mul hid)
        have hle : |(slice c d).eval h|≤0 :=
          le_of_tendsto_of_tendsto tendsto_const_nhds ht hb
        exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
      have hp : slice c d=0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        apply Set.Infinite.mono _ (Set.Ioi_infinite (0:ℝ))
        intro h hh
        exact heval h hh
      intro k hk
      have ha : k.1≤d := by omega
      have hcoeff := slice_coeff c d k.1 ha
      rw [hp, Polynomial.coeff_zero] at hcoeff
      have heq : d-k.1=k.2 := by omega
      rw [heq] at hcoeff
      exact hcoeff.symm
  intro k
  exact hdegree (k.1+k.2) k rfl

#print axioms slice_coeff
#print axioms mem_diagonal
#print axioms diagonal_sum
#print axioms tail_bound_from_lower_zero
#print axioms coefficients_of_positive_rays
end
end OracleObservationUniqueness

-- Integration fragment: append after exact ActualFiniteOrder.lean and the
-- ObservationUniqueness namespace body (imports lifted to top, keep RayOrder only once).
namespace OracleActualRay
open OraclePoissonMoments
open MeasureTheory
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
variable {T : Type*} [Fintype T] [DecidableEq T] [MeasurableSpace T] [MeasurableSingletonClass T]

theorem actual_countCoeff_eq_of_ray_eq (m : Model S) (m' : Model T)
    (he : ∀ h : ℝ, 0<h → ∀ z : ℂ, complexPgf m h 1 z = complexPgf m' h 1 z) :
    ∀ k : ℕ × ℕ, countCoeff m k = countCoeff m' k := by
  let c : ℕ × ℕ → ℝ := fun k => countCoeff m k-countCoeff m' k
  have hc : Summable (fun k => |c k|) := Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun k => by
      dsimp [c]
      calc
        |countCoeff m k-countCoeff m' k| ≤ |countCoeff m k|+|countCoeff m' k| := abs_sub _ _
        _ = _ := by rw [abs_of_nonneg (countCoeff_nonneg m k),abs_of_nonneg (countCoeff_nonneg m' k)])
    ((countCoeff_summable m).add (countCoeff_summable m'))
  have hz : ∀ h : ℝ, 0<h → ∀ x : ℝ, 0<x → x≤1/(1+h) →
      (∑' k : ℕ×ℕ, c k*(h*x)^k.1*x^k.2)=0 := by
    intro h hh x hx hxs
    have hH : 0<1+h := by linarith
    have hprod := (le_div_iff₀ hH).mp hxs
    have hhx : h*x≤1 := by nlinarith
    have hx1 : x≤1 := by nlinarith [mul_nonneg hh.le hx.le]
    have hsum (q : Model S) : Summable (fun k : ℕ×ℕ => countCoeff q k*(h*x)^k.1*x^k.2) :=
      Summable.of_nonneg_of_le
        (fun k => mul_nonneg (mul_nonneg (countCoeff_nonneg q k) (pow_nonneg (mul_nonneg hh.le hx.le) _)) (pow_nonneg hx.le _))
        (fun k => by
          have hA := pow_le_one₀ (mul_nonneg hh.le hx.le) hhx (n:=k.1)
          have hB := pow_le_one₀ hx.le hx1 (n:=k.2)
          nlinarith [mul_nonneg (countCoeff_nonneg q k) (sub_nonneg.mpr hA),
            mul_nonneg (mul_nonneg (countCoeff_nonneg q k) (pow_nonneg (mul_nonneg hh.le hx.le) k.1)) (sub_nonneg.mpr hB)])
        (countCoeff_summable q)
    have hsum' : Summable (fun k : ℕ×ℕ => countCoeff m' k*(h*x)^k.1*x^k.2) :=
      Summable.of_nonneg_of_le
        (fun k => mul_nonneg (mul_nonneg (countCoeff_nonneg m' k) (pow_nonneg (mul_nonneg hh.le hx.le) _)) (pow_nonneg hx.le _))
        (fun k => by
          have hA := pow_le_one₀ (mul_nonneg hh.le hx.le) hhx (n:=k.1)
          have hB := pow_le_one₀ hx.le hx1 (n:=k.2)
          nlinarith [mul_nonneg (countCoeff_nonneg m' k) (sub_nonneg.mpr hA),
            mul_nonneg (mul_nonneg (countCoeff_nonneg m' k) (pow_nonneg (mul_nonneg hh.le hx.le) k.1)) (sub_nonneg.mpr hB)])
        (countCoeff_summable m')
    have hobs := he h hh (x:ℂ)
    rw [complexPgf_real m h 1 x hh.le zero_le_one hx.le,
      complexPgf_real m' h 1 x hh.le zero_le_one hx.le] at hobs
    simp only [one_mul] at hobs
    have hsame : (∑' k : ℕ×ℕ, countCoeff m k*(h*x)^k.1*x^k.2) =
        (∑' k : ℕ×ℕ, countCoeff m' k*(h*x)^k.1*x^k.2) :=
      Complex.ofReal_injective hobs
    calc
      _ = ∑' k : ℕ×ℕ, (countCoeff m k*(h*x)^k.1*x^k.2 -
          countCoeff m' k*(h*x)^k.1*x^k.2) := by
        apply tsum_congr
        intro k
        dsimp [c]
        ring
      _ = _ := by rw [(hsum m).tsum_sub hsum', hsame, sub_self]
  intro k
  exact sub_eq_zero.mp (OracleObservationUniqueness.coefficients_of_positive_rays c hc hz k)


theorem actual_realCountMass_eq_of_ray_eq (m : Model S) (m' : Model T) (he : ∀ h : ℝ, 0<h → ∀ z : ℂ, complexPgf m h 1 z = complexPgf m' h 1 z) : ∀ n : Fin 2 →₀ ℕ, OracleBox.realCountMass (latent m) n = OracleBox.realCountMass (latent m') n := by
  intro n
  have hk := actual_countCoeff_eq_of_ray_eq m m' he (n 0,n 1)
  have hpair : pairCounts (n 0) (n 1) = n := by
    ext i
    fin_cases i <;> simp [pairCounts_zero,pairCounts_one]
  simpa only [countCoeff,hpair] using hk

#print axioms actual_realCountMass_eq_of_ray_eq

#print axioms actual_countCoeff_eq_of_ray_eq
end
end OracleActualRay




namespace OracleEntireOrder

theorem eq_zero_of_order_above_cap (f : ℂ → ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z) (M : ℕ)
    (hcap : f ≠ 0 → analyticOrderNatAt f 0 ≤ M)
    (hlarge : ((M+1 : ℕ) : ℕ∞) ≤ analyticOrderAt f 0) : f = 0 := by
  by_contra hn
  have ht : analyticOrderAt f 0 ≠ ⊤ := by
    intro h
    exact hn ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 hf).mp h)
  rw [← Nat.cast_analyticOrderNatAt ht] at hlarge
  have hnlarge : M+1 ≤ analyticOrderNatAt f 0 := by exact_mod_cast hlarge
  have hc := hcap hn
  omega

theorem equal_entire_of_difference_order (f g : ℂ → ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z) (M : ℕ)
    (hcap : (fun z => f z-g z) ≠ 0 → analyticOrderNatAt (fun z => f z-g z) 0 ≤ M)
    (hlarge : ((M+1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z => f z-g z) 0) :
    ∀ z, f z = g z := by
  have h := eq_zero_of_order_above_cap (fun z => f z-g z) (fun z => (hf z).sub (hg z))
    M hcap hlarge
  intro z
  exact sub_eq_zero.mp (congrFun h z)

#print axioms eq_zero_of_order_above_cap
#print axioms equal_entire_of_difference_order
end OracleEntireOrder

-- Integration fragment: after actual Model/actual_countCoeff_eq_of_ray_eq
-- and OracleClearedColumns plus OracleEntireOrder.
namespace OracleActualRay
open MeasureTheory Matrix OracleTiltedPath OracleSpectral
open scoped BigOperators Matrix.Norms.Operator
noncomputable section
set_option linter.unusedSectionVars false

variable {n s : ℕ}

def modelPencil (m : Model (Fin (n+1))) (h1 h2 : ℝ) :
    OracleClearedColumns.PencilPair n :=
  ⟨fun i => (m.π i : ℂ),
    (m.t1 • (Matrix.of m.Q1 + (-1:ℝ) • Matrix.diagonal m.d1)).map Complex.ofReal,
    (m.t1 • (h1 • Matrix.diagonal m.d1)).map Complex.ofReal,
    (m.t2 • (Matrix.of m.Q2 + (-1:ℝ) • Matrix.diagonal m.d2)).map Complex.ofReal,
    (m.t2 • (h2 • Matrix.diagonal m.d2)).map Complex.ofReal⟩

theorem modelPencil_read (m : Model (Fin (n+1))) (h1 h2 : ℝ) (z : ℂ) :
    complexPgf m h1 h2 z =
      pairExpRead (modelPencil m h1 h2).α
        ((modelPencil m h1 h2).A + z • (modelPencil m h1 h2).B)
        ((modelPencil m h1 h2).C + z • (modelPencil m h1 h2).D) := rfl

theorem modelPencil_B (m : Model (Fin (n+1))) (h1 h2 : ℝ) :
    (modelPencil m h1 h2).B =
      (Matrix.diagonal (fun i => m.t1*h1*m.d1 i)).map Complex.ofReal := by
  ext i j
  by_cases hij : i=j
  · subst j
    simp [modelPencil, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  · simp [modelPencil, Matrix.map_apply, Matrix.smul_apply, hij]

theorem modelPencil_D (m : Model (Fin (n+1))) (h1 h2 : ℝ) :
    (modelPencil m h1 h2).D =
      (Matrix.diagonal (fun i => m.t2*h2*m.d2 i)).map Complex.ofReal := by
  ext i j
  by_cases hij : i=j
  · subst j
    simp [modelPencil, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  · simp [modelPencil, Matrix.map_apply, Matrix.smul_apply, hij]

theorem modelPencil_B_injective (m : Model (Fin (n+1))) (h1 : ℝ) (hh1 : 0<h1)
    (hd : Function.Injective m.d1) :
    Function.Injective (fun i => m.t1*h1*m.d1 i) := by
  intro i j hij
  apply hd
  exact mul_left_cancel₀ (ne_of_gt (mul_pos m.ht1 hh1)) hij

theorem modelPencil_D_injective (m : Model (Fin (n+1))) (h2 : ℝ) (hh2 : 0<h2)
    (hd : Function.Injective m.d2) :
    Function.Injective (fun i => m.t2*h2*m.d2 i) := by
  intro i j hij
  apply hd
  exact mul_left_cancel₀ (ne_of_gt (mul_pos m.ht2 hh2)) hij

def rayDifference (m : Model (Fin (n+1))) (m' : Model (Fin (s+1))) (h1 h2 : ℝ) (z : ℂ) : ℂ :=
  let p := modelPencil m h1 h2
  let q := modelPencil m' h1 h2
  pairExpRead p.α (p.A+z • p.B) (p.C+z • p.D) -
    pairExpRead q.α (q.A+z • q.B) (q.C+z • q.D)

theorem rayDifference_eq (m : Model (Fin (n+1))) (m' : Model (Fin (s+1))) (h1 h2 : ℝ) :
    rayDifference m m' h1 h2 = (fun z => complexPgf m h1 h2 z-complexPgf m' h1 h2 z) := by
  funext z
  rw [modelPencil_read m h1 h2 z, modelPencil_read m' h1 h2 z]
  rfl

/-- Assemble actual model count laws from finite coefficients plus the actual
analytic ray order bound (the final bounded-order argument is separate). -/
theorem all_countCoeff_of_finite_and_ray_cap
    (m : Model (Fin (n+1))) (m' : Model (Fin (s+1))) (M : ℕ)
    (hfinite : ∀ k : ℕ×ℕ, k.1+k.2≤M → countCoeff m k=countCoeff m' k)
    (hcap : ∀ h : ℝ, 0<h → rayDifference m m' h 1 ≠ 0 →
      analyticOrderNatAt (rayDifference m m' h 1) 0 ≤ M) :
    ∀ k : ℕ×ℕ, countCoeff m k=countCoeff m' k := by
  apply actual_countCoeff_eq_of_ray_eq m m'
  intro h hh z
  have hcap' : (fun z => complexPgf m h 1 z-complexPgf m' h 1 z) ≠ 0 →
      analyticOrderNatAt (fun z => complexPgf m h 1 z-complexPgf m' h 1 z) 0 ≤ M := by
    simpa only [rayDifference_eq] using hcap h hh
  exact OracleEntireOrder.equal_entire_of_difference_order _ _
    (complexPgf_analytic m h 1) (complexPgf_analytic m' h 1) M hcap'
    (actual_finite_count_order m m' M hfinite h 1 hh.le zero_le_one) z

#print axioms modelPencil_read
#print axioms modelPencil_B
#print axioms modelPencil_D
#print axioms modelPencil_B_injective
#print axioms modelPencil_D_injective
#print axioms rayDifference_eq
#print axioms all_countCoeff_of_finite_and_ray_cap
end
end OracleActualRay
