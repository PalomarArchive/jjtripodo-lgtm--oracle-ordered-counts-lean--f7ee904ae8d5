module
public import Solution.Base
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Rev
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.FunProp

@[expose] public section

open scoped BigOperators
noncomputable section

namespace OracleHoldingReverse

def full (k : ℕ) (t : ℝ) (u : Fin k → ℝ) : Fin (k+1) → ℝ :=
  Fin.lastCases (t - ∑ r,u r) u

def revFree (k : ℕ) (t : ℝ) (u : Fin k → ℝ) : Fin k → ℝ :=
  fun r => full k t u r.castSucc.rev

theorem full_sum (k : ℕ) (t : ℝ) (u : Fin k → ℝ) :
    ∑ r,full k t u r = t := by
  rw [Fin.sum_univ_castSucc]
  simp only [full, Fin.lastCases_castSucc, Fin.lastCases_last]
  ring

theorem full_free_reverse (k : ℕ) (t : ℝ) (u : Fin k → ℝ) :
    full k t (revFree k t u) = fun r => full k t u r.rev := by
  have hsum : (∑ r : Fin (k+1), full k t u r.rev) = t := by
    calc
      (∑ r : Fin (k+1), full k t u r.rev) = ∑ r, full k t u r :=
        Equiv.sum_comp Fin.revPerm (full k t u)
      _ = t := full_sum k t u
  funext r
  refine Fin.lastCases ?_ (fun p => ?_) r
  · rw [Fin.sum_univ_castSucc] at hsum
    rw [show full k t (revFree k t u) (Fin.last k) = t - (∑ p : Fin k, revFree k t u p) by simp [full]]
    have he : (∑ p : Fin k, revFree k t u p) =
        ∑ p : Fin k, full k t u p.castSucc.rev := rfl
    rw [he]
    linarith
  · simp [full, revFree]

theorem revFree_involutive (k : ℕ) (t : ℝ) :
    Function.Involutive (revFree k t) := by
  intro u
  funext p
  change full k t (revFree k t u) p.castSucc.rev = u p
  rw [full_free_reverse]
  simp [full]

theorem full_pos_iff (k : ℕ) (t : ℝ) (u : Fin k → ℝ) :
    (∀ r, 0 < full k t u r) ↔ ((∀ r, 0 < u r) ∧ ∑ r,u r < t) := by
  constructor
  · intro h
    exact ⟨fun r => by simpa [full] using h r.castSucc,
      sub_pos.mp (by simpa [full] using h (Fin.last k))⟩
  · rintro ⟨h1,h2⟩ r
    refine Fin.lastCases ?_ (fun p => ?_) r
    · simpa [full] using sub_pos.mpr h2
    · simpa [full] using h1 p

theorem reverse_positive_iff (k : ℕ) (t : ℝ) (u : Fin k → ℝ) :
    ((∀ r, 0 < revFree k t u r) ∧ ∑ r,revFree k t u r < t) ↔
      ((∀ r, 0 < u r) ∧ ∑ r,u r < t) := by
  rw [← full_pos_iff, ← full_pos_iff, full_free_reverse]
  constructor
  · intro h r
    simpa using h r.rev
  · intro h r
    exact h r.rev

theorem reward_reverse (k : ℕ) (t : ℝ) (u : Fin k → ℝ) (a : Fin (k+1) → ℝ) :
    (∑ r, a r.rev * full k t (revFree k t u) r) = ∑ r, a r * full k t u r := by
  rw [full_free_reverse]
  exact Equiv.sum_comp Fin.revPerm (fun r => a r * full k t u r)

#print axioms full_free_reverse
#print axioms revFree_involutive
#print axioms reverse_positive_iff
#print axioms reward_reverse

end OracleHoldingReverse

namespace OracleWordReverse

def weight {S : Type*} (k : ℕ) (P : S → S → ℝ) (f : Fin (k+1) → S) : ℝ :=
  ∏ j : Fin k, P (f j.castSucc) (f j.succ)

def reversed {S : Type*} (π : S → ℝ) (P : S → S → ℝ) (i j : S) :=
  π j * P j i / π i

theorem product_endpoints (k : ℕ) (a : Fin (k+1) → ℝ) :
    a (Fin.last k) * (∏ j : Fin k, a j.castSucc) = a 0 * ∏ j : Fin k, a j.succ := by
  rw [mul_comm (a (Fin.last k)), ← Fin.prod_univ_castSucc, Fin.prod_univ_succ]

theorem path_weight_reverse {S : Type*} (k : ℕ) (π : S → ℝ) (hπ : ∀ i, 0 < π i)
    (P : S → S → ℝ) (f : Fin (k+1) → S) :
    π (f 0) * weight k P f =
      π (f (Fin.last k)) * weight k (reversed π P) (fun r => f r.rev) := by
  unfold weight
  have hRev : (∏ j : Fin k, reversed π P (f j.castSucc.rev) (f j.succ.rev)) =
      ∏ j : Fin k, reversed π P (f j.succ) (f j.castSucc) := by
    simp_rw [Fin.rev_castSucc, Fin.rev_succ]
    exact Equiv.prod_comp Fin.revPerm (fun j => reversed π P (f j.succ) (f j.castSucc))
  rw [hRev]
  unfold reversed
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have hN : (∏ j : Fin k, π (f j.succ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => ne_of_gt (hπ _))
  have h := product_endpoints k (fun r => π (f r))
  rw [← mul_div_assoc]
  apply (eq_div_iff hN).2
  calc
    π (f 0) * (∏ j : Fin k, P (f j.castSucc) (f j.succ)) * (∏ j : Fin k, π (f j.succ)) =
      (π (f 0) * (∏ j : Fin k, π (f j.succ))) * (∏ j : Fin k, P (f j.castSucc) (f j.succ)) := by ring
    _ = π (f (Fin.last k)) * ((∏ j : Fin k, π (f j.castSucc)) * (∏ j : Fin k, P (f j.castSucc) (f j.succ))) := by rw [← h]; ring

#print axioms path_weight_reverse
end OracleWordReverse


namespace OracleHoldingReverse

open MeasureTheory Set
open scoped ENNReal

theorem full_add (k : ℕ) (t s : ℝ) (u v : Fin k → ℝ) :
    full k (t+s) (u+v) = full k t u + full k s v := by
  funext r
  refine Fin.lastCases ?_ (fun p => ?_) r
  · simp only [full,Fin.lastCases_last,Pi.add_apply,Finset.sum_add_distrib]
    ring
  · simp [full]

theorem full_smul (k : ℕ) (t a : ℝ) (u : Fin k → ℝ) :
    full k (a*t) (a • u) = a • full k t u := by
  funext r
  refine Fin.lastCases ?_ (fun p => ?_) r
  · simp only [full,Fin.lastCases_last,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    ring
  · simp [full]

theorem revFree_add (k : ℕ) (t s : ℝ) (u v : Fin k → ℝ) :
    revFree k (t+s) (u+v) = revFree k t u + revFree k s v := by
  funext r
  simp [revFree,full_add]

theorem revFree_smul (k : ℕ) (t a : ℝ) (u : Fin k → ℝ) :
    revFree k (a*t) (a • u) = a • revFree k t u := by
  funext r
  simp [revFree,full_smul]

noncomputable def reverseLinear (k : ℕ) : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) where
  toFun := revFree k 0
  invFun := revFree k 0
  left_inv := revFree_involutive k 0
  right_inv := revFree_involutive k 0
  map_add' u v := by simpa using revFree_add k 0 0 u v
  map_smul' a u := by simpa using revFree_smul k 0 a u

theorem reverseLinear_symm (k : ℕ) : (reverseLinear k).symm = reverseLinear k := by
  ext u r
  rfl

theorem reverse_affine (k : ℕ) (t : ℝ) :
    revFree k t = (fun x => revFree k t 0 + x) ∘ reverseLinear k := by
  funext u
  change revFree k t u = revFree k t 0 + revFree k 0 u
  simpa only [add_zero, zero_add] using revFree_add k t 0 (0 : Fin k → ℝ) u

theorem reverseLinear_det_abs (k : ℕ) :
    |LinearMap.det (reverseLinear k : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ))| = 1 := by
  have h := (reverseLinear k).det_mul_det_symm
  rw [reverseLinear_symm] at h
  have h2 : |LinearMap.det (reverseLinear k : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ))| *
      |LinearMap.det (reverseLinear k : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ))| = 1 := by
    rw [← abs_mul,h,abs_one]
  nlinarith [abs_nonneg (LinearMap.det (reverseLinear k : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)))]

theorem reverse_measurable (k : ℕ) (t : ℝ) : Measurable (revFree k t) := by
  rw [reverse_affine]
  exact measurable_const.add (reverseLinear k).toLinearMap.continuous_of_finiteDimensional.measurable

theorem reverse_map_volume (k : ℕ) (t : ℝ) :
    Measure.map (revFree k t) volume = volume := by
  have hn : LinearMap.det (reverseLinear k : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) ≠ 0 :=
    (reverseLinear k).isUnit_det'.ne_zero
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (Fin k → ℝ)) hn
  rw [abs_inv, reverseLinear_det_abs, inv_one, ENNReal.ofReal_one, one_smul] at hmap
  have hg : Measurable (fun x : Fin k → ℝ => revFree k t 0 + x) := measurable_const.add measurable_id
  have hf : Measurable (fun x : Fin k → ℝ => reverseLinear k x) :=
    (reverseLinear k).toLinearMap.continuous_of_finiteDimensional.measurable
  rw [reverse_affine]
  change Measure.map ((fun x : Fin k → ℝ => revFree k t 0 + x) ∘ (fun x => reverseLinear k x)) volume = volume
  rw [← Measure.map_map hg hf]
  change Measure.map (fun x : Fin k → ℝ => revFree k t 0 + x) (Measure.map (reverseLinear k).toLinearMap volume) = volume
  rw [hmap]
  exact MeasureTheory.map_add_left_eq_self volume (revFree k t 0)

def dwellSimplex (k : ℕ) (t : ℝ) : Set (Fin k → ℝ) :=
  {u | (∀ j, 0 < u j) ∧ ∑ j,u j < t}

theorem dwell_measurable (k : ℕ) (t : ℝ) : MeasurableSet (dwellSimplex k t) := by
  have h1 : MeasurableSet {u : Fin k → ℝ | ∀ j, 0 < u j} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun j => measurableSet_lt measurable_const (measurable_pi_apply j))
  have h2 : MeasurableSet {u : Fin k → ℝ | ∑ j,u j < t} :=
    measurableSet_lt (by fun_prop) measurable_const
  exact h1.inter h2

theorem reverse_preimage_simplex (k : ℕ) (t : ℝ) :
    (revFree k t) ⁻¹' dwellSimplex k t = dwellSimplex k t := by
  ext u
  exact reverse_positive_iff k t u

theorem reverse_map_dwell (k : ℕ) (t : ℝ) :
    Measure.map (revFree k t) (volume.restrict (dwellSimplex k t)) =
      volume.restrict (dwellSimplex k t) := by
  ext s hs
  have hm := reverse_measurable k t
  rw [Measure.map_apply hm hs,Measure.restrict_apply (hm hs),Measure.restrict_apply hs]
  calc
    volume ((revFree k t) ⁻¹' s ∩ dwellSimplex k t) =
      volume ((revFree k t) ⁻¹' (s ∩ dwellSimplex k t)) := by rw [preimage_inter,reverse_preimage_simplex]
    _ = Measure.map (revFree k t) volume (s ∩ dwellSimplex k t) :=
      (Measure.map_apply hm (hs.inter (dwell_measurable k t))).symm
    _ = volume (s ∩ dwellSimplex k t) := by rw [reverse_map_volume]

#print axioms reverseLinear_det_abs
#print axioms reverse_map_volume
#print axioms reverse_map_dwell
end OracleHoldingReverse

namespace OraclePhysicalReverse
open OracleHoldingReverse OracleWordReverse
open MeasureTheory Set
open scoped ENNReal BigOperators
variable {S : Type*}

theorem word_weight_eq (k : ℕ) (P : S → S → ℝ) (f : Fin (k+1) → S) :
    OracleWordReverse.weight k P f = OracleWord.wordWeight P k (f 0) (fun j => f j.succ) := by
  induction k with
  | zero => simp [OracleWordReverse.weight,OracleWord.wordWeight]
  | succ k ih =>
    unfold OracleWordReverse.weight
    rw [Fin.prod_univ_succ,OracleWord.wordWeight]
    simp only [Fin.castSucc_zero,Fin.castSucc_succ]
    rw [← ih (fun j => f j.succ)]
    rfl

theorem literal_weight_eq (k : ℕ) (P : S → S → ℝ) (i : S) (w : Fin k → S) :
    OracleWordReverse.weight k P (Fin.cons i w) = OracleWord.wordWeight P k i w := by
  rw [word_weight_eq]
  simp

def statePathEquiv (k : ℕ) : S × (Fin k → S) ≃ (Fin (k+1) → S) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun j => f j.succ)
  left_inv p := by rcases p with ⟨i,w⟩; simp
  right_inv f := Fin.cons_self_tail f

def reverseFull (k : ℕ) : (Fin (k+1) → S) ≃ (Fin (k+1) → S) where
  toFun f r := f r.rev
  invFun f r := f r.rev
  left_inv f := by funext r; simp
  right_inv f := by funext r; simp

def reversePath (k : ℕ) : (S × (Fin k → S)) ≃ (S × (Fin k → S)) :=
  (statePathEquiv k).trans ((reverseFull k).trans (statePathEquiv k).symm)

theorem reward_sum (d : S → ℝ) (i : S) (k : ℕ) (w : Fin k → S) (t : ℝ) (u : Fin k → ℝ) :
    OracleLaw.reward d i k w t u = ∑ r, d (Fin.cons (α := fun _ => S) i w r) * full k t u r := by
  rw [Fin.sum_univ_castSucc]
  unfold OracleLaw.reward OracleLaw.endState
  simp only [full,Fin.lastCases_last,Fin.lastCases_castSucc,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

def wordReward (k : ℕ) (d : S → ℝ) (f : Fin (k+1) → S) (t : ℝ) (u : Fin k → ℝ) :=
  ∑ r,d (f r) * full k t u r

theorem wordReward_reverse (k : ℕ) (d : S → ℝ) (f : Fin (k+1) → S) (t : ℝ) (u : Fin k → ℝ) :
    wordReward k d (fun r => f r.rev) t (revFree k t u) = wordReward k d f t u :=
  reward_reverse k t u (fun r => d (f r))

theorem wordReward_measurable (k : ℕ) (d : S → ℝ) (f : Fin (k+1) → S) (t : ℝ) :
    Measurable (wordReward k d f t) := by
  let i := f 0
  let w : Fin k → S := fun j => f j.succ
  have he : Fin.cons i w = f := Fin.cons_self_tail f
  have h : wordReward k d f t = OracleLaw.reward d i k w t := by
    funext u
    rw [reward_sum,he]
    rfl
  rw [h]
  exact (OracleLaw.reward_continuous d i k w t).measurable

def wordIntervalMass (k : ℕ) (d : S → ℝ) (f : Fin (k+1) → S) (t : ℝ) (A : Set ℝ) : ℝ≥0∞ :=
  (volume.restrict (dwellSimplex k t)) ((wordReward k d f t) ⁻¹' A)

theorem wordIntervalMass_reverse (k : ℕ) (d : S → ℝ) (f : Fin (k+1) → S) (t : ℝ)
    (A : Set ℝ) (hA : MeasurableSet A) :
    wordIntervalMass k d (fun r => f r.rev) t A = wordIntervalMass k d f t A := by
  unfold wordIntervalMass
  let μ := volume.restrict (dwellSimplex k t)
  have hMap : Measure.map (revFree k t) μ = μ := reverse_map_dwell k t
  have hpre : (revFree k t) ⁻¹' ((wordReward k d (fun r => f r.rev) t) ⁻¹' A) =
      (wordReward k d f t) ⁻¹' A := by
    ext u
    change wordReward k d (fun r => f r.rev) t (revFree k t u) ∈ A ↔ wordReward k d f t u ∈ A
    rw [wordReward_reverse]
  calc
    μ (wordReward k d (fun r => f r.rev) t ⁻¹' A) =
      (Measure.map (revFree k t) μ) (wordReward k d (fun r => f r.rev) t ⁻¹' A) := by rw [hMap]
    _ = μ ((revFree k t) ⁻¹' (wordReward k d (fun r => f r.rev) t ⁻¹' A)) :=
      Measure.map_apply (reverse_measurable k t) ((wordReward_measurable k d _ t) hA)
    _ = μ (wordReward k d f t ⁻¹' A) := by rw [hpre]

#print axioms word_weight_eq
#print axioms literal_weight_eq
#print axioms reward_sum
#print axioms wordIntervalMass_reverse
end OraclePhysicalReverse


namespace OraclePhysicalReverse
open OracleHoldingReverse OracleWordReverse OracleLaw OraclePhysical OracleAssembly
open MeasureTheory Set
open scoped BigOperators ENNReal
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
set_option linter.unusedSectionVars false

def wordMass (P : S → S → ℝ) (d : S → ℝ) (Λ t : ℝ) (k : ℕ)
    (p : S × (Fin k → S)) (A : Set ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-Λ*t) * Λ^k * OracleWordReverse.weight k P (statePathEquiv k p)) *
    wordIntervalMass k d (statePathEquiv k p) t A

theorem wordMass_eval (P : S → S → ℝ) (d : S → ℝ) (Λ t : ℝ) (k : ℕ)
    (i : S) (w : Fin k → S) (A : Set ℝ) (hA : MeasurableSet A) :
    pathMeasure P d i Λ t k w (Prod.fst ⁻¹' A) = wordMass P d Λ t k (i,w) A := by
  unfold pathMeasure wordMass wordIntervalMass
  rw [smul_apply,smul_eq_mul,Measure.map_apply
    ((OracleLaw.reward_continuous d i k w t).measurable.prodMk measurable_const) (measurable_fst hA)]
  have he : (fun u => (OracleLaw.reward d i k w t u,OracleLaw.endState i k w)) ⁻¹' (Prod.fst ⁻¹' A) =
      (wordReward k d (statePathEquiv k (i,w)) t) ⁻¹' A := by
    ext u
    change OracleLaw.reward d i k w t u ∈ A ↔ wordReward k d (statePathEquiv k (i,w)) t u ∈ A
    rw [reward_sum]
    rfl
  rw [he]
  change _ = ENNReal.ofReal (Real.exp (-Λ*t) * Λ^k * OracleWordReverse.weight k P (Fin.cons i w)) * _
  rw [literal_weight_eq]
  rfl

theorem wordMass_end_eval (P : S → S → ℝ) (d : S → ℝ) (Λ t : ℝ) (k : ℕ)
    (i j : S) (w : Fin k → S) (A : Set ℝ) (hA : MeasurableSet A) :
    pathMeasure P d i Λ t k w (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' {j}) =
      if endState i k w = j then wordMass P d Λ t k (i,w) A else 0 := by
  classical
  unfold pathMeasure
  rw [smul_apply,smul_eq_mul,Measure.map_apply
    ((OracleLaw.reward_continuous d i k w t).measurable.prodMk measurable_const)
      ((measurable_fst hA).inter (measurable_snd (measurableSet_singleton _)))]
  split_ifs with he
  · have hpre : (fun u => (OracleLaw.reward d i k w t u,OracleLaw.endState i k w)) ⁻¹'
        (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' {j}) =
      (fun u => (OracleLaw.reward d i k w t u,OracleLaw.endState i k w)) ⁻¹'
        (Prod.fst ⁻¹' A) := by ext u; simp [he]
    rw [hpre]
    have h := wordMass_eval P d Λ t k i w A hA
    unfold pathMeasure at h
    rw [smul_apply,smul_eq_mul,Measure.map_apply
      ((OracleLaw.reward_continuous d i k w t).measurable.prodMk measurable_const) (measurable_fst hA)] at h
    exact h
  · have hpre : (fun u => (OracleLaw.reward d i k w t u,OracleLaw.endState i k w)) ⁻¹'
      (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' {j}) = ∅ := by ext u; simp [he]
    simp [hpre]

theorem endRewardLaw_eval (P : S → S → ℝ) (d : S → ℝ) (i j : S) (Λ t : ℝ)
    (A : Set ℝ) (hA : MeasurableSet A) :
    endRewardLaw P d i j Λ t A =
      ∑' k : ℕ, ∑ w : Fin k → S,
        if endState i k w = j then wordMass P d Λ t k (i,w) A else 0 := by
  unfold endRewardLaw uniformizedLaw
  rw [Measure.map_apply measurable_fst hA,Measure.restrict_apply (measurable_fst hA),
    Measure.sum_apply _ ((measurable_fst hA).inter (measurable_snd (measurableSet_singleton _)))]
  simp_rw [Measure.sum_apply _ ((measurable_fst hA).inter (measurable_snd (measurableSet_singleton _))),
    tsum_fintype,wordMass_end_eval P d Λ t _ i j _ A hA]

theorem rewardLaw_eval (P : S → S → ℝ) (d : S → ℝ) (i : S) (Λ t : ℝ)
    (A : Set ℝ) (hA : MeasurableSet A) :
    rewardLaw P d i Λ t A = ∑' k : ℕ, ∑ w : Fin k → S, wordMass P d Λ t k (i,w) A := by
  rw [rewardLaw,Measure.map_apply measurable_fst hA,uniformizedLaw,
    Measure.sum_apply _ (measurable_fst hA)]
  simp_rw [Measure.sum_apply _ (measurable_fst hA),tsum_fintype,wordMass_eval P d Λ t _ i _ A hA]

theorem reversePath_first (k : ℕ) (p : S × (Fin k → S)) :
    (reversePath k p).1 = endState p.1 k p.2 := by
  change statePathEquiv k p (Fin.rev 0) = endState p.1 k p.2
  rw [Fin.rev_zero]
  rfl

theorem reversePath_full (k : ℕ) (p : S × (Fin k → S)) :
    statePathEquiv k (reversePath k p) = fun r => statePathEquiv k p r.rev := by
  change statePathEquiv k ((statePathEquiv k).symm (reverseFull k (statePathEquiv k p))) = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem wordMass_reverse (P : S → S → ℝ) (d π : S → ℝ) (hπ : ∀ i, 0 < π i)
    (_hΛ : 0 ≤ Λ) (_hP : ∀ i j, 0 ≤ P i j) (t : ℝ) (k : ℕ)
    (p : S × (Fin k → S)) (A : Set ℝ) (hA : MeasurableSet A) :
    ENNReal.ofReal (π p.1) * wordMass P d Λ t k p A =
      ENNReal.ofReal (π (reversePath k p).1) *
        wordMass (reversed π P) d Λ t k (reversePath k p) A := by
  unfold wordMass
  rw [reversePath_full,wordIntervalMass_reverse k d _ t A hA,reversePath_first]
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (hπ _).le,← ENNReal.ofReal_mul (hπ _).le]
  congr 2
  have h := path_weight_reverse k π hπ P (statePathEquiv k p)
  change π p.1 * OracleWordReverse.weight k P (statePathEquiv k p) =
    π (endState p.1 k p.2) * OracleWordReverse.weight k (reversed π P)
      (fun r => statePathEquiv k p r.rev) at h
  linear_combination (Real.exp (-Λ*t) * Λ^k) * h

theorem level_reverse (P : S → S → ℝ) (d π : S → ℝ) (hπ : ∀ i, 0 < π i)
    (hΛ : 0 ≤ Λ) (hP : ∀ i j, 0 ≤ P i j) (t : ℝ) (k : ℕ)
    (j : S) (A : Set ℝ) (hA : MeasurableSet A) :
    (∑ i, ∑ w : Fin k → S, ENNReal.ofReal (π i) *
      (if endState i k w = j then wordMass P d Λ t k (i,w) A else 0)) =
      ENNReal.ofReal (π j) * ∑ w : Fin k → S, wordMass (reversed π P) d Λ t k (j,w) A := by
  classical
  let f : S × (Fin k → S) → ℝ≥0∞ := fun p => ENNReal.ofReal (π p.1) *
    (if endState p.1 k p.2 = j then wordMass P d Λ t k p A else 0)
  let g : S × (Fin k → S) → ℝ≥0∞ := fun p => if p.1 = j then
    ENNReal.ofReal (π p.1) * wordMass (reversed π P) d Λ t k p A else 0
  have he (p : S × (Fin k → S)) : f p = g (reversePath k p) := by
    unfold f g
    rw [reversePath_first]
    split_ifs with hj
    · rw [← reversePath_first]
      exact wordMass_reverse P d π hπ hΛ hP t k p A hA
    · simp
  change (∑ i, ∑ w : Fin k → S, f (i,w)) = _
  rw [← Fintype.sum_prod_type f]
  simp_rw [he]
  rw [Equiv.sum_comp (reversePath k) g,Fintype.sum_prod_type g]
  unfold g
  rw [Finset.sum_eq_single j]
  · simp [Finset.mul_sum]
  · intro i _ hi; simp [hi]
  · simp

theorem stationary_end_reward_reverse (P : S → S → ℝ) (d π : S → ℝ)
    (hπ : ∀ i, 0 < π i) (Λ t : ℝ) (hΛ : 0 ≤ Λ) (hP : ∀ i j, 0 ≤ P i j) (j : S) :
    firstEnd P d π Λ t j = ENNReal.ofReal (π j) • rewardLaw (reversed π P) d j Λ t := by
  ext A hA
  rw [firstEnd,weightedEnd,Measure.sum_apply _ hA,tsum_fintype]
  simp_rw [smul_apply,smul_eq_mul,endRewardLaw_eval P d _ j Λ t A hA]
  let a : S → ℕ → ℝ≥0∞ := fun i k => ENNReal.ofReal (π i) *
    ∑ w : Fin k → S, if endState i k w = j then wordMass P d Λ t k (i,w) A else 0
  simp_rw [← ENNReal.tsum_mul_left]
  change (∑ i : S, ∑' k : ℕ, a i k) = _
  calc
    (∑ i : S, ∑' k : ℕ, a i k) = ∑' i : S, ∑' k : ℕ, a i k := (tsum_fintype _).symm
    _ = ∑' k : ℕ, ∑' i : S, a i k := tsum_comm
    _ = ∑' k : ℕ, ENNReal.ofReal (π j) * ∑ w : Fin k → S, wordMass (reversed π P) d Λ t k (j,w) A := by
      apply tsum_congr
      intro k
      rw [tsum_fintype]
      unfold a
      calc
        (∑ i : S, ENNReal.ofReal (π i) * ∑ w : Fin k → S, if endState i k w = j then wordMass P d Λ t k (i,w) A else 0) =
          ∑ i : S, ∑ w : Fin k → S, ENNReal.ofReal (π i) * (if endState i k w = j then wordMass P d Λ t k (i,w) A else 0) := by simp_rw [Finset.mul_sum]
        _ = _ := level_reverse P d π hπ hΛ hP t k j A hA
    _ = _ := by rw [rewardLaw_eval (reversed π P) d j Λ t A hA,ENNReal.tsum_mul_left]

#print axioms wordMass_eval
#print axioms endRewardLaw_eval
#print axioms wordMass_reverse
#print axioms level_reverse
#print axioms stationary_end_reward_reverse
end OraclePhysicalReverse

namespace OraclePhysicalReverse
open OracleHoldingReverse OracleWordReverse OracleLaw OraclePhysical OracleAssembly OracleBox OracleDensityCompare OracleCompleteInverse
open MeasureTheory Set
open scoped BigOperators ENNReal
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
set_option linter.unusedSectionVars false

theorem reversed_nonneg (π : S → ℝ) (hπ : ∀ i, 0 < π i)
    (P : S → S → ℝ) (hP : ∀ i j, 0 ≤ P i j) :
    ∀ i j, 0 ≤ reversed π P i j :=
  fun i j => div_nonneg (mul_nonneg (hπ j).le (hP j i)) (hπ i).le

theorem reversed_rowsum (π : S → ℝ) (hπ : ∀ i, 0 < π i)
    (P : S → S → ℝ) (hstat : ∀ i, ∑ j, π j * P j i = π i) :
    ∀ i, ∑ j, reversed π P i j = 1 := by
  intro i
  unfold reversed
  rw [← Finset.sum_div,hstat,div_self (ne_of_gt (hπ i))]

theorem reversed_generator (π : S → ℝ) (hπ : ∀ i, 0 < π i) (P : S → S → ℝ) (Λ : ℝ) :
    generator (reversed π P) Λ = reverseRate π (generator P Λ) := by
  funext i j
  unfold generator reversed reverseRate
  by_cases h : i = j
  · subst j
    simp [ne_of_gt (hπ i),mul_div_cancel_left₀]
  · simp only [ite_eq_right h,ite_eq_right (Ne.symm h),sub_zero]
    ring

theorem canonical_stationary (π : S → ℝ) (Q : S → S → ℝ)
    (hstat : ∀ i, ∑ j, π j * Q j i = 0) :
    ∀ i, ∑ j, π j * uniformizationTransition Q j i = π i := by
  intro i
  unfold uniformizationTransition
  simp_rw [mul_add,← mul_div_assoc,Finset.sum_add_distrib,← Finset.sum_div,hstat,zero_div,add_zero]
  classical
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp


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
  classical
  let P1 := uniformizationTransition Q1
  let P2 := uniformizationTransition Q2
  let P1' := uniformizationTransition Q1'
  let P2' := uniformizationTransition Q2'
  let L1 := uniformizationRate Q1
  let L2 := uniformizationRate Q2
  let L1' := uniformizationRate Q1'
  let L2' := uniformizationRate Q2'
  obtain ⟨hl1,hp1,hrow1,hgen1⟩ := canonical_uniformization_valid Q1 hQ1 hr1
  obtain ⟨hl2,hp2,hrow2,hgen2⟩ := canonical_uniformization_valid Q2 hQ2 hr2
  obtain ⟨hl1',hp1',hrow1',hgen1'⟩ := canonical_uniformization_valid Q1' hQ1' hr1'
  obtain ⟨hl2',hp2',hrow2',hgen2'⟩ := canonical_uniformization_valid Q2' hQ2' hr2'
  let F := firstEnd P1 d1 π L1 t1
  let F' := firstEnd P1' d1' π' L1' t1
  let G : S → Measure ℝ := fun i => rewardLaw P2 d2 i L2 t2
  let G' : T → Measure ℝ := fun i => rewardLaw P2' d2' i L2' t2
  let H : S → Measure ℝ := fun i => rewardLaw (reversed π P1) d1 i L1 t1
  let H' : T → Measure ℝ := fun i => rewardLaw (reversed π' P1') d1' i L1' t1
  have hpRev := reversed_nonneg π hπ P1 hp1
  have hpRev' := reversed_nonneg π' hπ' P1' hp1'
  have hrRev := reversed_rowsum π hπ P1 (canonical_stationary π Q1 hst)
  have hrRev' := reversed_rowsum π' hπ' P1' (canonical_stationary π' Q1' hst')
  have hG2 : generator P2 L2 = Q2 := hgen2
  have hG2' : generator P2' L2' = Q2' := hgen2'
  have hR1 : generator (reversed π P1) L1 = reverseRate π Q1 := by
    rw [reversed_generator π hπ P1 L1,show generator P1 L1 = Q1 from hgen1]
  have hR1' : generator (reversed π' P1') L1' = reverseRate π' Q1' := by
    rw [reversed_generator π' hπ' P1' L1',show generator P1' L1' = Q1' from hgen1']
  have R2 : RowDensityData t2 d2 Q2 G := by
    rw [← hG2]
    exact uniformizedRowDensityData P2 d2 hd2 L2 t2 hl2.le ht2 hp2 hrow2
  have R2' : RowDensityData t2 d2' Q2' G' := by
    rw [← hG2']
    exact uniformizedRowDensityData P2' d2' hd2' L2' t2 hl2'.le ht2 hp2' hrow2'
  have R1 : RowDensityData t1 d1 (reverseRate π Q1) H := by
    rw [← hR1]
    exact uniformizedRowDensityData (reversed π P1) d1 hd1 L1 t1 hl1.le ht1 hpRev hrRev
  have R1' : RowDensityData t1 d1' (reverseRate π' Q1') H' := by
    rw [← hR1']
    exact uniformizedRowDensityData (reversed π' P1') d1' hd1' L1' t1 hl1'.le ht1 hpRev' hrRev'
  have : ∀ i, IsFiniteMeasure (F i) := fun i => firstEnd_finite P1 d1 π i L1 t1 hl1.le ht1 hp1 hrow1
  have : ∀ i, IsFiniteMeasure (F' i) := fun i => firstEnd_finite P1' d1' π' i L1' t1 hl1'.le ht1 hp1' hrow1'
  have : ∀ i, IsFiniteMeasure (G i) := fun i => rewardLaw_finite P2 d2 i L2 t2 hl2.le ht2 hp2 hrow2
  have : ∀ i, IsFiniteMeasure (G' i) := fun i => rewardLaw_finite P2' d2' i L2' t2 hl2'.le ht2 hp2' hrow2'
  have : IsFiniteMeasure (twoBinLaw F G) := twoBinLaw_finite F G
  have : IsFiniteMeasure (twoBinLaw F' G') := twoBinLaw_finite F' G'
  let B : ℝ := (∑ i, (d1 i+d2 i)) + (∑ j, (d1' j+d2' j))
  have hB : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun i _ => add_nonneg (hd10 i) (hd20 i))
    (Finset.sum_nonneg fun j _ => add_nonneg (hd10' j) (hd20' j))
  have hb (i : S) : d1 i+d2 i ≤ B :=
    (Finset.single_le_sum (fun j _ => add_nonneg (hd10 j) (hd20 j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => add_nonneg (hd10' j) (hd20' j)))
  have hb' (j : T) : d1' j+d2' j ≤ B :=
    (Finset.single_le_sum (fun i _ => add_nonneg (hd10' i) (hd20' i)) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => add_nonneg (hd10 i) (hd20 i)))
  have hd1B (i : S) : d1 i ≤ B := le_trans (le_add_of_nonneg_right (hd20 i)) (hb i)
  have hd2B (i : S) : d2 i ≤ B := le_trans (le_add_of_nonneg_left (hd10 i)) (hb i)
  have hd1B' (i : T) : d1' i ≤ B := le_trans (le_add_of_nonneg_right (hd20' i)) (hb' i)
  have hd2B' (i : T) : d2' i ≤ B := le_trans (le_add_of_nonneg_left (hd10' i)) (hb' i)
  let M := max t1 t2 * B
  have h1M : t1*B ≤ M := mul_le_mul_of_nonneg_right (le_max_left _ _) hB
  have h2M : t2*B ≤ M := mul_le_mul_of_nonneg_right (le_max_right _ _) hB
  have hSup := twoBinLaw_support_box F G M
    (fun i => support_of_larger _ h1M (firstEnd_support P1 d1 B hd10 hd1B π i L1 t1))
    (fun i => support_of_larger _ h2M (rewardLaw_support P2 d2 B hd20 hd2B i L2 t2))
  have hSup' := twoBinLaw_support_box F' G' M
    (fun i => support_of_larger _ h1M (firstEnd_support P1' d1' B hd10' hd1B' π' i L1' t1))
    (fun i => support_of_larger _ h2M (rewardLaw_support P2' d2' B hd20' hd2B' i L2' t2))
  exact OracleInverse.switch_generators_eq M t1 t2 ht1 ht2 F G H F' G' H'
    d1 d2 d1' d2' hd1 hd1' hd2 hd2' π π' hπ hπ' Q1 Q2 Q1' Q2' R2 R2' R1 R1'
    (firstEnd_atoms P1 d1 hd1 π hπ L1 t1 hl1.le ht1 hp1)
    (firstEnd_atoms P1' d1' hd1' π' hπ' L1' t1 hl1'.le ht1 hp1')
    (fun i => rewardLaw_univ P2 d2 i L2 t2 hl2.le ht2 hp2 hrow2)
    (fun i => rewardLaw_univ P2' d2' i L2' t2 hl2'.le ht2 hp2' hrow2')
    (fun i => rewardLaw_univ (reversed π P1) d1 i L1 t1 hl1.le ht1 hpRev hrRev)
    (fun i => rewardLaw_univ (reversed π' P1') d1' i L1' t1 hl1'.le ht1 hpRev' hrRev')
    (fun i => stationary_end_reward_reverse P1 d1 π hπ L1 t1 hl1.le hp1 i)
    (fun i => stationary_end_reward_reverse P1' d1' π' hπ' L1' t1 hl1'.le hp1' i)
    hSup hSup' hcount

#print axioms reversed_generator
#print axioms canonical_stationary
#print axioms generator_switch_exact
end OraclePhysicalReverse


namespace OraclePhysicalReverse
open OracleHoldingReverse OracleWordReverse OracleLaw OraclePhysical OracleAssembly OracleBox OracleDensityCompare OracleCompleteInverse
open MeasureTheory Set
open scoped BigOperators ENNReal
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
set_option linter.unusedSectionVars false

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
  classical
  let P1 := uniformizationTransition Q1
  let P2 := uniformizationTransition Q2
  let P1' := uniformizationTransition Q1'
  let P2' := uniformizationTransition Q2'
  let L1 := uniformizationRate Q1
  let L2 := uniformizationRate Q2
  let L1' := uniformizationRate Q1'
  let L2' := uniformizationRate Q2'
  obtain ⟨hl1,hp1,hrow1,_hgen1⟩ := canonical_uniformization_valid Q1 hQ1 hr1
  obtain ⟨hl2,hp2,hrow2,hgen2⟩ := canonical_uniformization_valid Q2 hQ2 hr2
  obtain ⟨hl1',hp1',hrow1',_hgen1'⟩ := canonical_uniformization_valid Q1' hQ1' hr1'
  obtain ⟨hl2',hp2',hrow2',hgen2'⟩ := canonical_uniformization_valid Q2' hQ2' hr2'
  let F := firstEnd P1 d1 π L1 t1
  let F' := firstEnd P1' d1' π' L1' t1
  let G : S → Measure ℝ := fun i => rewardLaw P2 d2 i L2 t2
  let G' : T → Measure ℝ := fun i => rewardLaw P2' d2' i L2' t2
  have hG2 : generator P2 L2 = Q2 := hgen2
  have hG2' : generator P2' L2' = Q2' := hgen2'
  have R2 : RowDensityData t2 d2 Q2 G := by
    rw [← hG2]
    exact uniformizedRowDensityData P2 d2 hd2 L2 t2 hl2.le ht2 hp2 hrow2
  have R2' : RowDensityData t2 d2' Q2' G' := by
    rw [← hG2']
    exact uniformizedRowDensityData P2' d2' hd2' L2' t2 hl2'.le ht2 hp2' hrow2'
  have : ∀ i, IsFiniteMeasure (F i) := fun i => firstEnd_finite P1 d1 π i L1 t1 hl1.le ht1 hp1 hrow1
  have : ∀ i, IsFiniteMeasure (F' i) := fun i => firstEnd_finite P1' d1' π' i L1' t1 hl1'.le ht1 hp1' hrow1'
  have : ∀ i, IsFiniteMeasure (G i) := fun i => rewardLaw_finite P2 d2 i L2 t2 hl2.le ht2 hp2 hrow2
  have : ∀ i, IsFiniteMeasure (G' i) := fun i => rewardLaw_finite P2' d2' i L2' t2 hl2'.le ht2 hp2' hrow2'
  have : IsFiniteMeasure (twoBinLaw F G) := twoBinLaw_finite F G
  have : IsFiniteMeasure (twoBinLaw F' G') := twoBinLaw_finite F' G'
  let B : ℝ := (∑ i, (d1 i+d2 i)) + (∑ j, (d1' j+d2' j))
  have hB : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun i _ => add_nonneg (hd10 i) (hd20 i))
    (Finset.sum_nonneg fun j _ => add_nonneg (hd10' j) (hd20' j))
  have hb (i : S) : d1 i+d2 i ≤ B :=
    (Finset.single_le_sum (fun j _ => add_nonneg (hd10 j) (hd20 j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => add_nonneg (hd10' j) (hd20' j)))
  have hb' (j : T) : d1' j+d2' j ≤ B :=
    (Finset.single_le_sum (fun i _ => add_nonneg (hd10' i) (hd20' i)) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => add_nonneg (hd10 i) (hd20 i)))
  have hd1B (i : S) : d1 i ≤ B := le_trans (le_add_of_nonneg_right (hd20 i)) (hb i)
  have hd2B (i : S) : d2 i ≤ B := le_trans (le_add_of_nonneg_left (hd10 i)) (hb i)
  have hd1B' (i : T) : d1' i ≤ B := le_trans (le_add_of_nonneg_right (hd20' i)) (hb' i)
  have hd2B' (i : T) : d2' i ≤ B := le_trans (le_add_of_nonneg_left (hd10' i)) (hb' i)
  let M := max t1 t2 * B
  have h1M : t1*B ≤ M := mul_le_mul_of_nonneg_right (le_max_left _ _) hB
  have h2M : t2*B ≤ M := mul_le_mul_of_nonneg_right (le_max_right _ _) hB
  have hSup := twoBinLaw_support_box F G M
    (fun i => support_of_larger _ h1M (firstEnd_support P1 d1 B hd10 hd1B π i L1 t1))
    (fun i => support_of_larger _ h2M (rewardLaw_support P2 d2 B hd20 hd2B i L2 t2))
  have hSup' := twoBinLaw_support_box F' G' M
    (fun i => support_of_larger _ h1M (firstEnd_support P1' d1' B hd10' hd1B' π' i L1' t1))
    (fun i => support_of_larger _ h2M (rewardLaw_support P2' d2' B hd20' hd2B' i L2' t2))
  obtain ⟨e,he,hq⟩ := OracleInverse.downstream_generator_eq M t2 ht2 F G F' G'
    (fun i => t1*d1 i) (fun i => t1*d1' i) d2 d2'
    (OracleAssembly.integrated_label_injective t1 ht1 d1 hd1)
    (OracleAssembly.integrated_label_injective t1 ht1 d1' hd1') hd2 hd2' Q2 Q2' R2 R2'
    (firstEnd_atoms P1 d1 hd1 π hπ L1 t1 hl1.le ht1 hp1)
    (firstEnd_atoms P1' d1' hd1' π' hπ' L1' t1 hl1'.le ht1 hp1')
    (fun i => rewardLaw_univ P2 d2 i L2 t2 hl2.le ht2 hp2 hrow2)
    (fun i => rewardLaw_univ P2' d2' i L2' t2 hl2'.le ht2 hp2' hrow2')
    hSup hSup' hcount
  exact ⟨e,fun i => ⟨mul_left_cancel₀ (ne_of_gt ht1) (he i).1,(he i).2⟩,hq⟩
#print axioms generator_downstream_exact

end OraclePhysicalReverse