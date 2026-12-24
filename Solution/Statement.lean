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

end
end OracleActualRay
