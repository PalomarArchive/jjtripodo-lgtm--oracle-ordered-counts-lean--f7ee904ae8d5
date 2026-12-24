module
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Nat

namespace OracleCTMC
def simplex (k : ℕ) (t : ℝ) : Set (Fin k → ℝ) :=
  {u | (∀ i, 0 < u i) ∧ ∑ i, u i < t}
end OracleCTMC

namespace OracleWord
def wordWeight {S : Type*} (P : S → S → ℝ) : (k : ℕ) → S → (Fin k → S) → ℝ
  | 0, _, _ => 1
  | k+1, i, w => P i (w 0) * wordWeight P k (w 0) (fun j => w j.succ)
end OracleWord

namespace OracleLaw
section
variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
def endState (i : S) (k : ℕ) (w : Fin k → S) : S := Fin.cons (α := fun _ => S) i w (Fin.last k)

def reward (d : S → ℝ) (i : S) (k : ℕ) (w : Fin k → S)
    (t : ℝ) (u : Fin k → ℝ) : ℝ :=
  t * d (endState i k w) +
    ∑ j : Fin k, (d (Fin.cons (α := fun _ => S) i w j.castSucc) - d (endState i k w)) * u j

noncomputable def pathMeasure (P : S → S → ℝ) (d : S → ℝ) (i : S) (Λ t : ℝ)
    (k : ℕ) (w : Fin k → S) : Measure (ℝ × S) :=
  ENNReal.ofReal (Real.exp (-Λ*t) * Λ^k * OracleWord.wordWeight P k i w) •
  Measure.map (fun u => (reward d i k w t u, endState i k w))
    (volume.restrict (OracleCTMC.simplex k t))

noncomputable def uniformizedLaw (P : S → S → ℝ) (d : S → ℝ) (i : S) (Λ t : ℝ) :
    Measure (ℝ × S) :=
  Measure.sum (fun k : ℕ => Measure.sum (fun w : Fin k → S => pathMeasure P d i Λ t k w))
end
section
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
noncomputable def endRewardLaw (P : S → S → ℝ) (d : S → ℝ) (i j : S) (Λ t : ℝ) : Measure ℝ :=
  Measure.map Prod.fst ((uniformizedLaw P d i Λ t).restrict (Prod.snd ⁻¹' {j}))
end
end OracleLaw

namespace OracleAssembly
noncomputable section
def weightedEnd {I : Type*} (alpha : I → ℝ≥0∞)
    (H : I → I → Measure ℝ) (j : I) : Measure ℝ :=
  Measure.sum fun i => alpha i • H i j

def twoBinLaw {I : Type*} (F G : I → Measure ℝ) : Measure (ℝ × ℝ) :=
  Measure.sum fun i => (F i).prod (G i)
end
end OracleAssembly

namespace OracleBox
noncomputable section
def realCountMass (μ : Measure (ℝ × ℝ)) (d : Fin 2 →₀ ℕ) : ℝ :=
  ∫ x, (Real.exp (-x.1) * x.1 ^ (d 0) / ((d 0).factorial : ℝ)) *
    (Real.exp (-x.2) * x.2 ^ (d 1) / ((d 1).factorial : ℝ)) ∂μ
end
end OracleBox

namespace OraclePhysical
noncomputable section
open OracleAssembly OracleBox
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
def generator (P : S → S → ℝ) (Λ : ℝ) (i j : S) : ℝ :=
  Λ * (P i j - if i = j then 1 else 0)

def uniformizationRate (Q : S → S → ℝ) : ℝ := 1 + ∑ i, |Q i i|

def uniformizationTransition (Q : S → S → ℝ) (i j : S) : ℝ :=
  (if i = j then 1 else 0) + Q i j / uniformizationRate Q

def rewardLaw (P : S → S → ℝ) (d : S → ℝ) (i : S) (Λ t : ℝ) : Measure ℝ :=
  (OracleLaw.uniformizedLaw P d i Λ t).map Prod.fst

def firstEnd (P : S → S → ℝ) (d : S → ℝ) (α : S → ℝ) (Λ t : ℝ)
    (j : S) : Measure ℝ :=
  weightedEnd (fun i => ENNReal.ofReal (α i))
    (fun i j => OracleLaw.endRewardLaw P d i j Λ t) j
end
end OraclePhysical

namespace OracleCompleteInverse
noncomputable section
open OraclePhysical OracleAssembly OracleBox
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
def generatorCountMass (Q : S → S → ℝ) (d α : S → ℝ) (t1 t2 : ℝ) (k : Fin 2 →₀ ℕ) : ℝ :=
  realCountMass (twoBinLaw (firstEnd (uniformizationTransition Q) d α
    (uniformizationRate Q) t1) (fun i => rewardLaw (uniformizationTransition Q) d i
      (uniformizationRate Q) t2)) k

theorem generator_homogeneous_exact {T : Type*} [Fintype T] [DecidableEq T]
    [MeasurableSpace T] [MeasurableSingletonClass T]
    (t1 t2 : ℝ) (ht1 : 0 < t1) (ht2 : 0 < t2)
    (Q : S → S → ℝ) (Q' : T → T → ℝ)
    (hQ : ∀ i j, i ≠ j → 0 ≤ Q i j) (hQ' : ∀ i j, i ≠ j → 0 ≤ Q' i j)
    (hr : ∀ i, ∑ j, Q i j = 0) (hr' : ∀ i, ∑ j, Q' i j = 0)
    (d : S → ℝ) (d' : T → ℝ) (hd : Function.Injective d) (hd' : Function.Injective d')
    (hd0 : ∀ i, 0 ≤ d i) (hd0' : ∀ j, 0 ≤ d' j)
    (α : S → ℝ) (α' : T → ℝ) (hα : ∀ i, 0 < α i) (hα' : ∀ j, 0 < α' j)
    (hcount : ∀ k : Fin 2 →₀ ℕ,
      generatorCountMass Q d α t1 t2 k = generatorCountMass Q' d' α' t1 t2 k) :
    ∃ e : S ≃ T, (∀ i, d i = d' (e i) ∧ α i = α' (e i)) ∧
      ∀ i j, Q i j = Q' (e i) (e j) := by
  sorry
end
end OracleCompleteInverse

namespace OraclePhysicalReverse
noncomputable section
open OraclePhysical OracleAssembly OracleBox
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
def switchCountMass (Q1 Q2 : S → S → ℝ) (d1 d2 π : S → ℝ) (t1 t2 : ℝ)
    (k : Fin 2 →₀ ℕ) : ℝ :=
  realCountMass (twoBinLaw (firstEnd (uniformizationTransition Q1) d1 π
    (uniformizationRate Q1) t1) (fun i => rewardLaw (uniformizationTransition Q2) d2 i
      (uniformizationRate Q2) t2)) k

theorem generator_switch_exact {T : Type*} [Fintype T] [DecidableEq T]
    [MeasurableSpace T] [MeasurableSingletonClass T]
    (t1 t2 : ℝ) (ht1 : 0 < t1) (ht2 : 0 < t2)
    (Q1 Q2 : S → S → ℝ) (Q1' Q2' : T → T → ℝ)
    (hQ1 : ∀ i j, i ≠ j → 0 ≤ Q1 i j) (hQ2 : ∀ i j, i ≠ j → 0 ≤ Q2 i j)
    (hQ1' : ∀ i j, i ≠ j → 0 ≤ Q1' i j) (hQ2' : ∀ i j, i ≠ j → 0 ≤ Q2' i j)
    (hr1 : ∀ i, ∑ j, Q1 i j = 0) (hr2 : ∀ i, ∑ j, Q2 i j = 0)
    (hr1' : ∀ i, ∑ j, Q1' i j = 0) (hr2' : ∀ i, ∑ j, Q2' i j = 0)
    (d1 d2 : S → ℝ) (d1' d2' : T → ℝ)
    (hd1 : Function.Injective d1) (hd2 : Function.Injective d2)
    (hd1' : Function.Injective d1') (hd2' : Function.Injective d2')
    (hd10 : ∀ i, 0 ≤ d1 i) (hd20 : ∀ i, 0 ≤ d2 i)
    (hd10' : ∀ j, 0 ≤ d1' j) (hd20' : ∀ j, 0 ≤ d2' j)
    (π : S → ℝ) (π' : T → ℝ) (hπ : ∀ i, 0 < π i) (hπ' : ∀ j, 0 < π' j)
    (hst : ∀ i, ∑ j, π j * Q1 j i = 0) (hst' : ∀ i, ∑ j, π' j * Q1' j i = 0)
    (hcount : ∀ k : Fin 2 →₀ ℕ, switchCountMass Q1 Q2 d1 d2 π t1 t2 k =
      switchCountMass Q1' Q2' d1' d2' π' t1 t2 k) :
    ∃ e : S ≃ T, (∀ i, d1 i = d1' (e i) ∧ d2 i = d2' (e i) ∧ π i = π' (e i)) ∧
      (∀ i j, Q1 i j = Q1' (e i) (e j)) ∧ ∀ i j, Q2 i j = Q2' (e i) (e j) := by
  sorry

theorem generator_downstream_exact {T : Type*} [Fintype T] [DecidableEq T]
    [MeasurableSpace T] [MeasurableSingletonClass T]
    (t1 t2 : ℝ) (ht1 : 0 < t1) (ht2 : 0 < t2)
    (Q1 Q2 : S → S → ℝ) (Q1' Q2' : T → T → ℝ)
    (hQ1 : ∀ i j, i ≠ j → 0 ≤ Q1 i j) (hQ2 : ∀ i j, i ≠ j → 0 ≤ Q2 i j)
    (hQ1' : ∀ i j, i ≠ j → 0 ≤ Q1' i j) (hQ2' : ∀ i j, i ≠ j → 0 ≤ Q2' i j)
    (hr1 : ∀ i, ∑ j, Q1 i j = 0) (hr2 : ∀ i, ∑ j, Q2 i j = 0)
    (hr1' : ∀ i, ∑ j, Q1' i j = 0) (hr2' : ∀ i, ∑ j, Q2' i j = 0)
    (d1 d2 : S → ℝ) (d1' d2' : T → ℝ)
    (hd1 : Function.Injective d1) (hd2 : Function.Injective d2)
    (hd1' : Function.Injective d1') (hd2' : Function.Injective d2')
    (hd10 : ∀ i, 0 ≤ d1 i) (hd20 : ∀ i, 0 ≤ d2 i)
    (hd10' : ∀ j, 0 ≤ d1' j) (hd20' : ∀ j, 0 ≤ d2' j)
    (π : S → ℝ) (π' : T → ℝ) (hπ : ∀ i, 0 < π i) (hπ' : ∀ j, 0 < π' j)
    (hcount : ∀ k : Fin 2 →₀ ℕ, switchCountMass Q1 Q2 d1 d2 π t1 t2 k =
      switchCountMass Q1' Q2' d1' d2' π' t1 t2 k) :
    ∃ e : S ≃ T, (∀ i, d1 i = d1' (e i) ∧ d2 i = d2' (e i)) ∧
      ∀ i j, Q2 i j = Q2' (e i) (e j) := by
  sorry

end
end OraclePhysicalReverse

namespace OraclePoissonMoments
noncomputable section
def pairCounts (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if i = 0 then a else b)

end
end OraclePoissonMoments

namespace OracleActualRay
open OraclePhysicalReverse OraclePoissonMoments OracleCompleteInverse
noncomputable section
variable {n s : ℕ}
def countCutoff (N : ℕ) : ℕ := 2*N^2-1 + 4*N^2*(4*N^2-1)*(N-1)

theorem generator_homogeneous_finite_exact
    (N : ℕ) (hn : n+1≤N) (hs : s+1≤N)
    (t1 t2 : ℝ) (ht1 : 0<t1) (ht2 : 0<t2)
    (Q : Fin (n+1) → Fin (n+1) → ℝ) (Q' : Fin (s+1) → Fin (s+1) → ℝ)
    (hQ : ∀ i j, i ≠ j → 0 ≤ Q i j) (hQ' : ∀ i j, i ≠ j → 0 ≤ Q' i j)
    (hr : ∀ i, ∑ j, Q i j = 0) (hr' : ∀ i, ∑ j, Q' i j = 0)
    (d : Fin (n+1) → ℝ) (d' : Fin (s+1) → ℝ) (hd : Function.Injective d) (hd' : Function.Injective d')
    (hd0 : ∀ i, 0 ≤ d i) (hd0' : ∀ i, 0 ≤ d' i)
    (α : Fin (n+1) → ℝ) (α' : Fin (s+1) → ℝ) (hα : ∀ i, 0 < α i) (hα' : ∀ i, 0 < α' i)
    (hcount : ∀ k : ℕ×ℕ, k.1+k.2≤countCutoff N →
      generatorCountMass Q d α t1 t2 (pairCounts k.1 k.2) =
      generatorCountMass Q' d' α' t1 t2 (pairCounts k.1 k.2)) :
    ∃ e : Fin (n+1) ≃ Fin (s+1), (∀ i, d i=d' (e i) ∧ α i=α' (e i)) ∧
      ∀ i j, Q i j=Q' (e i) (e j) := by
  sorry

theorem generator_switch_finite_countMass
    (N : ℕ) (hn : n+1≤N) (hs : s+1≤N)
    (t1 t2 : ℝ) (ht1 : 0<t1) (ht2 : 0<t2)
    (Q1 Q2 : Fin (n+1) → Fin (n+1) → ℝ) (Q1' Q2' : Fin (s+1) → Fin (s+1) → ℝ)
    (hQ1 : ∀ i j, i ≠ j → 0 ≤ Q1 i j) (hQ2 : ∀ i j, i ≠ j → 0 ≤ Q2 i j)
    (hQ1' : ∀ i j, i ≠ j → 0 ≤ Q1' i j) (hQ2' : ∀ i j, i ≠ j → 0 ≤ Q2' i j)
    (hr1 : ∀ i, ∑ j, Q1 i j = 0) (hr2 : ∀ i, ∑ j, Q2 i j = 0)
    (hr1' : ∀ i, ∑ j, Q1' i j = 0) (hr2' : ∀ i, ∑ j, Q2' i j = 0)
    (d1 d2 : Fin (n+1) → ℝ) (d1' d2' : Fin (s+1) → ℝ)
    (hd1 : Function.Injective d1) (hd2 : Function.Injective d2)
    (hd1' : Function.Injective d1') (hd2' : Function.Injective d2')
    (hd10 : ∀ i, 0 ≤ d1 i) (hd20 : ∀ i, 0 ≤ d2 i)
    (hd10' : ∀ i, 0 ≤ d1' i) (hd20' : ∀ i, 0 ≤ d2' i)
    (π : Fin (n+1) → ℝ) (π' : Fin (s+1) → ℝ) (hπ : ∀ i, 0≤π i) (hπ' : ∀ i, 0≤π' i)
    (hcount : ∀ k : Fin 2 →₀ ℕ, k 0+k 1≤countCutoff N →
       switchCountMass Q1 Q2 d1 d2 π t1 t2 k = switchCountMass Q1' Q2' d1' d2' π' t1 t2 k) :
    ∀ k : Fin 2 →₀ ℕ, switchCountMass Q1 Q2 d1 d2 π t1 t2 k = switchCountMass Q1' Q2' d1' d2' π' t1 t2 k := by
  sorry

theorem generator_switch_finite_exact
    (N : ℕ) (hn : n+1≤N) (hs : s+1≤N)
    (t1 t2 : ℝ) (ht1 : 0<t1) (ht2 : 0<t2)
    (Q1 Q2 : Fin (n+1) → Fin (n+1) → ℝ) (Q1' Q2' : Fin (s+1) → Fin (s+1) → ℝ)
    (hQ1 : ∀ i j, i ≠ j → 0 ≤ Q1 i j) (hQ2 : ∀ i j, i ≠ j → 0 ≤ Q2 i j)
    (hQ1' : ∀ i j, i ≠ j → 0 ≤ Q1' i j) (hQ2' : ∀ i j, i ≠ j → 0 ≤ Q2' i j)
    (hr1 : ∀ i, ∑ j, Q1 i j = 0) (hr2 : ∀ i, ∑ j, Q2 i j = 0)
    (hr1' : ∀ i, ∑ j, Q1' i j = 0) (hr2' : ∀ i, ∑ j, Q2' i j = 0)
    (d1 d2 : Fin (n+1) → ℝ) (d1' d2' : Fin (s+1) → ℝ)
    (hd1 : Function.Injective d1) (hd2 : Function.Injective d2)
    (hd1' : Function.Injective d1') (hd2' : Function.Injective d2')
    (hd10 : ∀ i, 0 ≤ d1 i) (hd20 : ∀ i, 0 ≤ d2 i)
    (hd10' : ∀ i, 0 ≤ d1' i) (hd20' : ∀ i, 0 ≤ d2' i)
    (π : Fin (n+1) → ℝ) (π' : Fin (s+1) → ℝ) (hπ : ∀ i, 0<π i) (hπ' : ∀ i, 0<π' i)
    (hst : ∀ i, ∑ j, π j * Q1 j i = 0) (hst' : ∀ i, ∑ j, π' j * Q1' j i = 0)
    (hcount : ∀ k : Fin 2 →₀ ℕ, k 0+k 1≤countCutoff N →
       switchCountMass Q1 Q2 d1 d2 π t1 t2 k = switchCountMass Q1' Q2' d1' d2' π' t1 t2 k) :
    ∃ e : Fin (n+1) ≃ Fin (s+1), (∀ i,d1 i=d1' (e i) ∧ d2 i=d2' (e i) ∧ π i=π' (e i)) ∧
      (∀ i j,Q1 i j=Q1' (e i) (e j)) ∧ ∀ i j,Q2 i j=Q2' (e i) (e j) := by
  sorry

theorem generator_downstream_finite_exact
    (N : ℕ) (hn : n+1≤N) (hs : s+1≤N)
    (t1 t2 : ℝ) (ht1 : 0<t1) (ht2 : 0<t2)
    (Q1 Q2 : Fin (n+1) → Fin (n+1) → ℝ) (Q1' Q2' : Fin (s+1) → Fin (s+1) → ℝ)
    (hQ1 : ∀ i j, i ≠ j → 0 ≤ Q1 i j) (hQ2 : ∀ i j, i ≠ j → 0 ≤ Q2 i j)
    (hQ1' : ∀ i j, i ≠ j → 0 ≤ Q1' i j) (hQ2' : ∀ i j, i ≠ j → 0 ≤ Q2' i j)
    (hr1 : ∀ i, ∑ j, Q1 i j = 0) (hr2 : ∀ i, ∑ j, Q2 i j = 0)
    (hr1' : ∀ i, ∑ j, Q1' i j = 0) (hr2' : ∀ i, ∑ j, Q2' i j = 0)
    (d1 d2 : Fin (n+1) → ℝ) (d1' d2' : Fin (s+1) → ℝ)
    (hd1 : Function.Injective d1) (hd2 : Function.Injective d2)
    (hd1' : Function.Injective d1') (hd2' : Function.Injective d2')
    (hd10 : ∀ i, 0 ≤ d1 i) (hd20 : ∀ i, 0 ≤ d2 i)
    (hd10' : ∀ i, 0 ≤ d1' i) (hd20' : ∀ i, 0 ≤ d2' i)
    (π : Fin (n+1) → ℝ) (π' : Fin (s+1) → ℝ) (hπ : ∀ i, 0<π i) (hπ' : ∀ i, 0<π' i)
    (hcount : ∀ k : Fin 2 →₀ ℕ, k 0+k 1≤countCutoff N →
       switchCountMass Q1 Q2 d1 d2 π t1 t2 k = switchCountMass Q1' Q2' d1' d2' π' t1 t2 k) :
    ∃ e : Fin (n+1) ≃ Fin (s+1), (∀ i,d1 i=d1' (e i) ∧ d2 i=d2' (e i)) ∧
      ∀ i j,Q2 i j=Q2' (e i) (e j) := by
  sorry

end
end OracleActualRay
