module
public import Solution.LocalGauge

@[expose] public section

namespace OracleLocalWronskian
open Matrix Filter Set
open scoped BigOperators Topology
variable {β : Type*} [Fintype β]
noncomputable section
set_option linter.unusedSectionVars false

theorem jet_weighted_sum (r : ℕ) (F : β → ℂ → ℂ) (f : ℂ → ℂ) (ω : β → ℂ)
    (s : Set ℂ) (hs : IsOpen s) (hF : ∀ x ∈ s, ∀ j, AnalyticAt ℂ (F j) x)
    (hf : Set.EqOn f (fun x => ∑ j, ω j * F j x) s)
    (x : ℂ) (hx : x ∈ s) :
    jet r f x = jetMatrix r F x *ᵥ ω := by
  funext i
  change iteratedDeriv i.val f x = ∑ j, iteratedDeriv i.val (F j) x * ω j
  rw [hf.iteratedDeriv_of_isOpen hs i.val hx]
  have hsum := iteratedDeriv_fun_sum (I := Finset.univ) (f := fun j y => ω j * F j y)
    (n := i.val) (x := x) (fun j _ => (analyticAt_const.fun_mul (hF x hx j)).contDiffAt)
  rw [hsum]
  apply Finset.sum_congr rfl
  intro j _
  rw [iteratedDeriv_const_mul_field]
  ring

theorem local_jet_weighted_gauge (r : ℕ) (F : β → ℂ → ℂ) (e : Fin r → β)
    (f : ℂ → ℂ) (ω : β → ℂ) (s : Set ℂ) (hs : IsOpen s) (hc : IsPreconnected s)
    (hr : 0 < r)
    (hF : ∀ x ∈ s, ∀ j, AnalyticAt ℂ (F j) x)
    (hf : Set.EqOn f (fun x => ∑ j, ω j * F j x) s)
    (hd : ∀ x ∈ s, (jetBasis r F e x).det ≠ 0)
    (hb : ∀ x ∈ s, ∀ j, (extendBlock r F e (F j) x).det = 0)
    (x y : ℂ) (hx : x ∈ s) (hy : y ∈ s) :
    ∃ U : Matrix (Fin r) (Fin r) ℂ, U.det ≠ 0 ∧
      jetMatrix r F y = U * jetMatrix r F x ∧
      jet r f y = U *ᵥ jet r f x := by
  let j := e ⟨0,hr⟩
  obtain ⟨U,hu,hM,_⟩ := local_jet_constant_gauge r F e (F j) s hs hc hF
    (fun x hx => hF x hx j) hd hb (fun x hx => hb x hx j) x y hx hy
  refine ⟨U,hu,hM,?_⟩
  rw [jet_weighted_sum r F f ω s hs hF hf y hy,jet_weighted_sum r F f ω s hs hF hf x hx,
    hM, Matrix.mulVec_mulVec]

#print axioms jet_weighted_sum
#print axioms local_jet_weighted_gauge
end
end OracleLocalWronskian
