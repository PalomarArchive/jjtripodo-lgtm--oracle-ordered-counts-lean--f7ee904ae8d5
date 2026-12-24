module
public import Solution.Statement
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
open MeasureTheory
open scoped BigOperators ENNReal

namespace OracleMoments
noncomputable section

variable {X I : Type*} [MeasurableSpace X] [TopologicalSpace X] [PolishSpace X]
    [BorelSpace X]

/-- The mixed monomial of a bounded continuous real measurement family. -/
def mixedMonomial (g : I → BoundedContinuousFunction X ℝ) (d : I →₀ ℕ) : BoundedContinuousFunction X ℝ :=
  d.prod fun i k => g i ^ k

/-- Equality of all mixed moments of a separating family determines every
finite Borel measure on a Polish space. The boundedness applies to the
measurement functions, not to the support of the measure. -/
theorem measure_eq_of_mixed_moments (g : I → BoundedContinuousFunction X ℝ)
    (sep : ∀ x y : X, x ≠ y → ∃ i : I, g i x ≠ g i y)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ d : I →₀ ℕ,
      ∫ x, mixedMonomial g d x ∂μ = ∫ x, mixedMonomial g d x ∂ν) :
    μ = ν := by
  classical
  let A : StarSubalgebra ℝ (BoundedContinuousFunction X ℝ) :=
    { (MvPolynomial.aeval g).range with
      star_mem' := by
        intro f hf
        have hs : star f = f := by
          ext x
          simp
        rwa [hs] }
  apply ext_of_forall_mem_subalgebra_integral_eq_of_polish (A := A)
  · intro x y hxy
    obtain ⟨i, hi⟩ := sep x y hxy
    refine ⟨fun x => g i x, ⟨BoundedContinuousFunction.toContinuousMapStarₐ ℝ (g i), ?_, rfl⟩, hi⟩
    apply StarSubalgebra.mem_map.mpr
    refine ⟨g i, ?_, rfl⟩
    change g i ∈ (MvPolynomial.aeval g).range
    exact ⟨MvPolynomial.X i, by simp⟩
  · intro f hf
    change f ∈ (MvPolynomial.aeval g).range at hf
    obtain ⟨p, rfl⟩ := hf
    rw [p.as_sum]
    simp only [map_sum]
    simp only [sum_apply]
    rw [integral_finsetSum, integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro d hd
      change (∫ a, (MvPolynomial.aeval g (MvPolynomial.monomial d (p.coeff d))) a ∂μ) =
        ∫ a, (MvPolynomial.aeval g (MvPolynomial.monomial d (p.coeff d))) a ∂ν
      simp only [MvPolynomial.aeval_monomial, mul_apply,
        BoundedContinuousFunction.algebraMap_apply, smul_eq_mul, mul_one]
      rw [integral_const_mul, integral_const_mul]
      exact congrArg ((p.coeff d) * ·) (h d)
    · intro d hd
      exact BoundedContinuousFunction.integrable ν _
    · intro d hd
      exact BoundedContinuousFunction.integrable μ _

/-- Positive bounded density weighting can be undone; equality of all
weighted mixed moments recovers the original finite measure. -/
theorem measure_eq_of_weighted_moments (g : I → BoundedContinuousFunction X ℝ)
    (sep : ∀ x y : X, x ≠ y → ∃ i : I, g i x ≠ g i y)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (w : X → ℝ) (hw : Measurable w) (hpos : ∀ x, 0 < w x)
    (hbound : ∀ x, w x ≤ 1)
    (h : ∀ d : I →₀ ℕ,
      ∫ x, w x * mixedMonomial g d x ∂μ =
      ∫ x, w x * mixedMonomial g d x ∂ν) : μ = ν := by
  let f : X → ℝ≥0∞ := fun x => ENNReal.ofReal (w x)
  have hm : Measurable f := hw.ennreal_ofReal
  have htop : ∀ x, f x ≠ ∞ := fun x => ENNReal.ofReal_ne_top
  have hzero : ∀ x, f x ≠ 0 := fun x => ENNReal.ofReal_ne_zero_iff.mpr (hpos x)
  have hb : ∀ x, f x ≤ 1 := fun x => by
    simpa [f] using ENNReal.ofReal_le_ofReal (hbound x)
  have : IsFiniteMeasure (μ.withDensity f) := by
    apply isFiniteMeasure_withDensity
    exact ne_of_lt ((lintegral_mono hb).trans_lt (by simp))
  have : IsFiniteMeasure (ν.withDensity f) := by
    apply isFiniteMeasure_withDensity
    exact ne_of_lt ((lintegral_mono hb).trans_lt (by simp))
  have heq : μ.withDensity f = ν.withDensity f := by
    apply measure_eq_of_mixed_moments g sep
    intro d
    rw [integral_withDensity_eq_integral_toReal_smul hm
        (Filter.Eventually.of_forall fun x => lt_top_iff_ne_top.mpr (htop x)),
      integral_withDensity_eq_integral_toReal_smul hm
        (Filter.Eventually.of_forall fun x => lt_top_iff_ne_top.mpr (htop x))]
    simpa [f, ENNReal.toReal_ofReal (hpos _).le, smul_eq_mul] using h d
  calc
    μ = (μ.withDensity f).withDensity (fun x => (f x)⁻¹) :=
      (withDensity_inv_same₀ hm.aemeasurable (Filter.Eventually.of_forall hzero)
        (Filter.Eventually.of_forall htop)).symm
    _ = (ν.withDensity f).withDensity (fun x => (f x)⁻¹) := by rw [heq]
    _ = ν := withDensity_inv_same₀ hm.aemeasurable
      (Filter.Eventually.of_forall hzero) (Filter.Eventually.of_forall htop)

variable [Fintype I]

/-- Literal mixed-Poisson count probability: conditionally independent
Poisson counts with rates given by the measurement family. -/
def mixedCountMass (g : I → BoundedContinuousFunction X ℝ)
    (μ : Measure X) (d : I →₀ ℕ) : ℝ :=
  ∫ x, Real.exp (-(∑ i, g i x)) * mixedMonomial g d x /
    (d.prod fun _ k => (k.factorial : ℝ)) ∂μ

omit [MeasurableSpace X] [PolishSpace X] [BorelSpace X] in
/-- The joint count integrand is exactly the product of the individual
Poisson mass factors, including bins with zero counts. -/
theorem count_kernel_product (g : I → BoundedContinuousFunction X ℝ)
    (d : I →₀ ℕ) (x : X) :
    Real.exp (-(∑ i, g i x)) * mixedMonomial g d x /
      (d.prod fun _ k => (k.factorial : ℝ)) =
    ∏ i, Real.exp (-(g i x)) * (g i x) ^ (d i) / ((d i).factorial : ℝ) := by
  classical
  unfold mixedMonomial
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => by simp)]
  rw [← Finset.sum_neg_distrib, Real.exp_sum, Finset.prod_div_distrib,
    Finset.prod_mul_distrib]
  rw [prod_apply]
  simp

#print axioms count_kernel_product

/-- Exact equality of ordinary mixed-Poisson count probabilities implies
equality of latent laws on a Polish space, for bounded nonnegative
coordinate rates separating the latent points. No atom or density
assumption on the latent measures is needed. -/
theorem measure_eq_of_mixed_poisson_counts (g : I → BoundedContinuousFunction X ℝ)
    (sep : ∀ x y : X, x ≠ y → ∃ i : I, g i x ≠ g i y)
    (nonneg : ∀ i x, 0 ≤ g i x)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ d : I →₀ ℕ, mixedCountMass g μ d = mixedCountMass g ν d) : μ = ν := by
  classical
  let w : X → ℝ := fun x => Real.exp (-(∑ i, g i x))
  apply measure_eq_of_weighted_moments g sep μ ν w
  · exact (Real.continuous_exp.comp ((continuous_finsetSum _ fun i _ =>
      (g i).continuous).neg)).measurable
  · intro x
    exact Real.exp_pos _
  · intro x
    change Real.exp (-(∑ i, g i x)) ≤ 1
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun i _ => nonneg i x))
  · intro d
    have hden : (d.prod fun _ k => (k.factorial : ℝ)) ≠ 0 := by
      unfold Finsupp.prod
      exact Finset.prod_ne_zero_iff.mpr fun i _ => by positivity
    have hd := h d
    unfold mixedCountMass at hd
    rw [integral_div, integral_div] at hd
    exact (div_left_inj₀ hden).mp hd

#print axioms measure_eq_of_mixed_poisson_counts

#print axioms measure_eq_of_weighted_moments

#print axioms measure_eq_of_mixed_moments
end

end OracleMoments



open MeasureTheory Set
open scoped ENNReal

namespace OracleAssembly
noncomputable section

/-- The actual restricted first-coordinate fiber of a bivariate latent law. -/
def verticalRaw (μ : Measure (ℝ × ℝ)) (a : ℝ) : Measure ℝ :=
  (μ.restrict (Prod.fst ⁻¹' {a})).map Prod.snd

/-- The actual restricted second-coordinate fiber of a bivariate latent law. -/
def horizontalRaw (μ : Measure (ℝ × ℝ)) (b : ℝ) : Measure ℝ :=
  (μ.restrict (Prod.snd ⁻¹' {b})).map Prod.fst

theorem verticalRaw_apply (μ : Measure (ℝ × ℝ)) (a : ℝ) (s : Set ℝ)
    (hs : MeasurableSet s) :
    verticalRaw μ a s = μ (Prod.snd ⁻¹' s ∩ Prod.fst ⁻¹' {a}) := by
  rw [verticalRaw, Measure.map_apply measurable_snd hs,
    Measure.restrict_apply (measurable_snd hs)]

theorem horizontalRaw_apply (μ : Measure (ℝ × ℝ)) (b : ℝ) (s : Set ℝ)
    (hs : MeasurableSet s) :
    horizontalRaw μ b s = μ (Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' {b}) := by
  rw [horizontalRaw, Measure.map_apply measurable_fst hs,
    Measure.restrict_apply (measurable_fst hs)]

theorem verticalRaw_mass (μ : Measure (ℝ × ℝ)) (a : ℝ) :
    verticalRaw μ a univ = μ.map Prod.fst {a} := by
  rw [verticalRaw_apply _ _ _ MeasurableSet.univ,
    Measure.map_apply measurable_fst (measurableSet_singleton _)]
  simp

theorem horizontalRaw_mass (μ : Measure (ℝ × ℝ)) (b : ℝ) :
    horizontalRaw μ b univ = μ.map Prod.snd {b} := by
  rw [horizontalRaw_apply _ _ _ MeasurableSet.univ,
    Measure.map_apply measurable_snd (measurableSet_singleton _)]
  simp

theorem verticalRaw_atom (μ : Measure (ℝ × ℝ)) (a b : ℝ) :
    verticalRaw μ a {b} = μ {(a,b)} := by
  rw [verticalRaw_apply _ _ _ (measurableSet_singleton _)]
  congr 1
  ext p
  simp [Prod.ext_iff, and_comm]

theorem horizontalRaw_atom (μ : Measure (ℝ × ℝ)) (a b : ℝ) :
    horizontalRaw μ b {a} = μ {(a,b)} := by
  rw [horizontalRaw_apply _ _ _ (measurableSet_singleton _)]
  congr 1
  ext p
  simp [Prod.ext_iff]

/-- Normalization on a positive finite-mass first-coordinate fiber. -/
def verticalLaw (μ : Measure (ℝ × ℝ)) (a : ℝ) : Measure ℝ :=
  (μ.map Prod.fst {a})⁻¹ • verticalRaw μ a

/-- Normalization on a positive finite-mass second-coordinate fiber. -/
def horizontalLaw (μ : Measure (ℝ × ℝ)) (b : ℝ) : Measure ℝ :=
  (μ.map Prod.snd {b})⁻¹ • horizontalRaw μ b

theorem verticalLaw_mass (μ : Measure (ℝ × ℝ)) (a : ℝ)
    (h0 : μ.map Prod.fst {a} ≠ 0) (ht : μ.map Prod.fst {a} ≠ ∞) :
    verticalLaw μ a univ = 1 := by
  rw [verticalLaw, smul_apply, verticalRaw_mass, smul_eq_mul,
    ENNReal.inv_mul_cancel h0 ht]

theorem horizontalLaw_mass (μ : Measure (ℝ × ℝ)) (b : ℝ)
    (h0 : μ.map Prod.snd {b} ≠ 0) (ht : μ.map Prod.snd {b} ≠ ∞) :
    horizontalLaw μ b univ = 1 := by
  rw [horizontalLaw, smul_apply, horizontalRaw_mass, smul_eq_mul,
    ENNReal.inv_mul_cancel h0 ht]

/-- A raw slice of the known form m times a row law is inverted exactly,
even when the row law itself has atoms or singular components. -/
theorem verticalLaw_eq_row (μ : Measure (ℝ × ℝ)) (a : ℝ) (m : ℝ≥0∞)
    (h0 : m ≠ 0) (ht : m ≠ ∞) (row : Measure ℝ)
    (hm : μ.map Prod.fst {a} = m) (h : verticalRaw μ a = m • row) :
    verticalLaw μ a = row := by
  rw [verticalLaw, hm, h, smul_smul, ENNReal.inv_mul_cancel h0 ht, one_smul]

theorem horizontalLaw_eq_row (μ : Measure (ℝ × ℝ)) (b : ℝ) (m : ℝ≥0∞)
    (h0 : m ≠ 0) (ht : m ≠ ∞) (row : Measure ℝ)
    (hm : μ.map Prod.snd {b} = m) (h : horizontalRaw μ b = m • row) :
    horizontalLaw μ b = row := by
  rw [horizontalLaw, hm, h, smul_smul, ENNReal.inv_mul_cancel h0 ht, one_smul]

/-- The full joint atom graph follows from the first marginal atom
classification and the vertical row atom classification. This does not
assume a graph for the joint law. -/
theorem joint_atom_graph_of_rows {I : Type*}
    (μ : Measure (ℝ × ℝ)) (a b : I → ℝ)
    (hMarginal : ∀ x, μ.map Prod.fst {x} ≠ 0 ↔ ∃ i, a i = x)
    (row : I → Measure ℝ)
    (hraw : ∀ i, verticalRaw μ (a i) = (μ.map Prod.fst {a i}) • row i)
    (hrow : ∀ i y, row i {y} ≠ 0 ↔ b i = y) :
    ∀ x y, μ {(x,y)} ≠ 0 ↔ ∃ i, a i = x ∧ b i = y := by
  intro x y
  constructor
  · intro hn
    have hm : μ.map Prod.fst {x} ≠ 0 := by
      intro hzero
      apply hn
      rw [← verticalRaw_atom]
      exact measure_mono_null (Set.subset_univ _) (by rwa [verticalRaw_mass])
    obtain ⟨i, hi⟩ := (hMarginal x).mp hm
    have hn' : row i {y} ≠ 0 := by
      intro hz
      apply hn
      rw [← verticalRaw_atom, ← hi, hraw, smul_apply, smul_eq_mul, hz, mul_zero]
    exact ⟨i,hi,(hrow i y).mp hn'⟩
  · rintro ⟨i,rfl,rfl⟩
    rw [← verticalRaw_atom, hraw, smul_apply, smul_eq_mul]
    exact mul_ne_zero ((hMarginal (a i)).mpr ⟨i,rfl⟩) ((hrow i (b i)).mpr rfl)

/-- Distinct physical intensities give distinct integrated atom labels. -/
theorem integrated_label_injective {I : Type*} (t : ℝ) (ht : 0 < t)
    (d : I → ℝ) (hd : Function.Injective d) :
    Function.Injective (fun i => t*d i) := by
  intro i j h
  exact hd (mul_left_cancel₀ (ne_of_gt ht) h)

/-- The joint atomic support is a graph pairing the two unknown calibrations.
The unknown state sets may differ. Equal observed latent measures and the
proved atom-graph property give an actual reindexing equivalence. -/
theorem equiv_of_joint_atom_graph {I J : Type*}
    (μ ν : Measure (ℝ × ℝ)) (heq : μ = ν)
    (a b : I → ℝ) (c d : J → ℝ)
    (ha : Function.Injective a) (hc : Function.Injective c)
    (hμ : ∀ x y : ℝ, μ {(x,y)} ≠ 0 ↔ ∃ i : I, a i = x ∧ b i = y)
    (hν : ∀ x y : ℝ, ν {(x,y)} ≠ 0 ↔ ∃ j : J, c j = x ∧ d j = y) :
    ∃ e : I ≃ J, ∀ i, a i = c (e i) ∧ b i = d (e i) := by
  classical
  subst ν
  have hmatch : ∀ i : I, ∃ j : J, c j = a i ∧ d j = b i := by
    intro i
    exact (hν (a i) (b i)).mp ((hμ (a i) (b i)).mpr ⟨i,rfl,rfl⟩)
  choose f hf using hmatch
  have hinj : Function.Injective f := by
    intro i j hij
    apply ha
    rw [← (hf i).1, ← (hf j).1, hij]
  have hsurj : Function.Surjective f := by
    intro j
    obtain ⟨i,hi,_⟩ := (hμ (c j) (d j)).mp
      ((hν (c j) (d j)).mpr ⟨j,rfl,rfl⟩)
    exact ⟨i, hc ((hf i).1.trans hi)⟩
  exact ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩, fun i => ⟨(hf i).1.symm,(hf i).2.symm⟩⟩

/-- Identical joint measures identify paired signatures and all normalized
row measures once the actual raw-slice identities have been established. -/
theorem rows_eq_of_joint_atom_graph {I J : Type*}
    (μ ν : Measure (ℝ × ℝ)) (heq : μ = ν)
    (a b : I → ℝ) (c d : J → ℝ)
    (ha : Function.Injective a) (hc : Function.Injective c)
    (hμ : ∀ x y : ℝ, μ {(x,y)} ≠ 0 ↔ ∃ i : I, a i = x ∧ b i = y)
    (hν : ∀ x y : ℝ, ν {(x,y)} ≠ 0 ↔ ∃ j : J, c j = x ∧ d j = y) :
    ∃ e : I ≃ J, ∀ i,
      a i = c (e i) ∧ b i = d (e i) ∧
      verticalLaw μ (a i) = verticalLaw ν (c (e i)) ∧
      horizontalLaw μ (b i) = horizontalLaw ν (d (e i)) := by
  obtain ⟨e,he⟩ := equiv_of_joint_atom_graph μ ν heq a b c d ha hc hμ hν
  refine ⟨e, fun i => ⟨(he i).1,(he i).2,?_,?_⟩⟩
  · rw [heq, (he i).1]
  · rw [heq, (he i).2]

/-- Measure-theoretic assembly for two candidate model families. All
slice claims concern raw restricted measures, not a postulated inverse.
The output is a common unknown-state relabeling and equality of each
actual forward and reverse conditional row law. -/
theorem actual_rows_eq {I J : Type*}
    (μ ν : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (heq : μ = ν)
    (a b : I → ℝ) (c d : J → ℝ)
    (ha : Function.Injective a) (hc : Function.Injective c)
    (hMarginalμ : ∀ x, μ.map Prod.fst {x} ≠ 0 ↔ ∃ i, a i = x)
    (hMarginalν : ∀ x, ν.map Prod.fst {x} ≠ 0 ↔ ∃ j, c j = x)
    (p r : I → Measure ℝ) (p' r' : J → Measure ℝ)
    (hrawμ : ∀ i, verticalRaw μ (a i) = (μ.map Prod.fst {a i}) • p i)
    (hrawν : ∀ j, verticalRaw ν (c j) = (ν.map Prod.fst {c j}) • p' j)
    (hrowμ : ∀ i y, p i {y} ≠ 0 ↔ b i = y)
    (hrowν : ∀ j y, p' j {y} ≠ 0 ↔ d j = y)
    (hbackμ : ∀ i, horizontalRaw μ (b i) = (μ.map Prod.snd {b i}) • r i)
    (hbackν : ∀ j, horizontalRaw ν (d j) = (ν.map Prod.snd {d j}) • r' j) :
    ∃ e : I ≃ J, ∀ i, a i = c (e i) ∧ b i = d (e i) ∧
      p i = p' (e i) ∧ r i = r' (e i) := by
  have hGraphμ := joint_atom_graph_of_rows μ a b hMarginalμ p hrawμ hrowμ
  have hGraphν := joint_atom_graph_of_rows ν c d hMarginalν p' hrawν hrowν
  obtain ⟨e,he⟩ := rows_eq_of_joint_atom_graph μ ν heq a b c d ha hc hGraphμ hGraphν
  have hpos2μ (i : I) : μ.map Prod.snd {b i} ≠ 0 := by
    intro hz
    have ha' : μ {(a i,b i)} ≠ 0 := (hGraphμ _ _).mpr ⟨i,rfl,rfl⟩
    apply ha'
    rw [← horizontalRaw_atom]
    exact measure_mono_null (Set.subset_univ _) (by rwa [horizontalRaw_mass])
  have hpos2ν (j : J) : ν.map Prod.snd {d j} ≠ 0 := by
    intro hz
    have hc' : ν {(c j,d j)} ≠ 0 := (hGraphν _ _).mpr ⟨j,rfl,rfl⟩
    apply hc'
    rw [← horizontalRaw_atom]
    exact measure_mono_null (Set.subset_univ _) (by rwa [horizontalRaw_mass])
  refine ⟨e,fun i => ⟨(he i).1,(he i).2.1,?_,?_⟩⟩
  · have hp := verticalLaw_eq_row μ (a i) (μ.map Prod.fst {a i})
      ((hMarginalμ _).mpr ⟨i,rfl⟩) (measure_ne_top _ _) (p i) rfl (hrawμ i)
    have hp' := verticalLaw_eq_row ν (c (e i)) (ν.map Prod.fst {c (e i)})
      ((hMarginalν _).mpr ⟨e i,rfl⟩) (measure_ne_top _ _) (p' (e i)) rfl (hrawν (e i))
    exact hp.symm.trans ((he i).2.2.1.trans hp')
  · have hr := horizontalLaw_eq_row μ (b i) (μ.map Prod.snd {b i})
      (hpos2μ i) (measure_ne_top _ _) (r i) rfl (hbackμ i)
    have hr' := horizontalLaw_eq_row ν (d (e i)) (ν.map Prod.snd {d (e i)})
      (hpos2ν (e i)) (measure_ne_top _ _) (r' (e i)) rfl (hbackν (e i))
    exact hr.symm.trans ((he i).2.2.2.trans hr')

/-- Exact reconstruction of a second-bin diagonal rate from the ratio
of the joint no-jump atom and first-bin no-jump atom. -/
theorem diag_second_from_atoms (t α q r α' q' r' : ℝ) (ht : 0 < t)
    (hα : 0 < α) (_hα' : 0 < α')
    (hfirst : α * Real.exp q = α' * Real.exp q')
    (hjoint : α * Real.exp (q + t*r) = α' * Real.exp (q' + t*r')) :
    r = r' := by
  have hh : α * Real.exp q ≠ 0 := ne_of_gt (mul_pos hα (Real.exp_pos _))
  rw [Real.exp_add, Real.exp_add, ← mul_assoc, ← mul_assoc, ← hfirst] at hjoint
  exact mul_left_cancel₀ (ne_of_gt ht)
    (Real.exp_injective (mul_left_cancel₀ hh hjoint))

/-- A stationary first-bin start makes the analogous reversed ratio valid.
The first contribution is now the diagonal being identified. -/
theorem diag_first_from_atoms (t α q r α' q' r' : ℝ) (ht : 0 < t)
    (hα : 0 < α) (_hα' : 0 < α')
    (hsecond : α * Real.exp r = α' * Real.exp r')
    (hjoint : α * Real.exp (t*q + r) = α' * Real.exp (t*q' + r')) :
    q = q' := by
  apply diag_second_from_atoms t α r q α' r' q' ht hα _hα' hsecond
  simpa [add_comm] using hjoint

theorem start_from_atom (t α q α' q' : ℝ) (hq : q = q')
    (h : α * Real.exp (t*q) = α' * Real.exp (t*q')) :
    α = α' := by
  rw [hq] at h
  exact mul_right_cancel₀ (Real.exp_ne_zero _) h

/-- Reversing a stationary generator with positive weights is involutive.
The full matrix including diagonals is covered. -/
def reverseRate {I : Type*} (π : I → ℝ) (Q : I → I → ℝ) (i j : I) : ℝ :=
  π j / π i * Q j i

theorem reverseRate_involutive {I : Type*} (π : I → ℝ)
    (hπ : ∀ i, 0 < π i) (Q : I → I → ℝ) :
    reverseRate π (reverseRate π Q) = Q := by
  funext i j
  unfold reverseRate
  field_simp [ne_of_gt (hπ i), ne_of_gt (hπ j)]

/-- Equality of actual reversed generator entries after common relabeling
recovers every entry of the original first-bin generator. -/
theorem originalRates_eq_of_reversed {I J : Type*} (e : I ≃ J)
    (π : I → ℝ) (π' : J → ℝ)
    (hπ : ∀ i, 0 < π i) (hstart : ∀ i, π i = π' (e i))
    (Q : I → I → ℝ) (Q' : J → J → ℝ)
    (hrev : ∀ i j, reverseRate π Q i j = reverseRate π' Q' (e i) (e j)) :
    ∀ i j, Q i j = Q' (e i) (e j) := by
  intro i j
  have hh := hrev j i
  unfold reverseRate at hh
  rw [← hstart i, ← hstart j] at hh
  exact mul_left_cancel₀ (div_ne_zero (ne_of_gt (hπ i)) (ne_of_gt (hπ j))) hh

#print axioms reverseRate_involutive
#print axioms originalRates_eq_of_reversed
#print axioms actual_rows_eq
#print axioms joint_atom_graph_of_rows
#print axioms integrated_label_injective
#print axioms verticalRaw_atom
#print axioms horizontalRaw_atom
#print axioms verticalLaw_eq_row
#print axioms horizontalLaw_eq_row
#print axioms equiv_of_joint_atom_graph
#print axioms rows_eq_of_joint_atom_graph
#print axioms diag_second_from_atoms
#print axioms diag_first_from_atoms
#print axioms start_from_atom

end
end OracleAssembly



open MeasureTheory Set
open scoped ENNReal

namespace OracleBox
noncomputable section

abbrev Box (M : ℝ) := Set.Icc (0 : ℝ) M × Set.Icc (0 : ℝ) M

def jointPoint (M : ℝ) (x : Box M) : ℝ × ℝ := (x.1.1,x.2.1)

instance (M : ℝ) : PolishSpace (Set.Icc (0 : ℝ) M) := isClosed_Icc.polishSpace

def coordinates (M : ℝ) (i : Fin 2) : BoundedContinuousFunction (Box M) ℝ :=
  if i = 0 then
    BoundedContinuousFunction.mkOfCompact ⟨fun x => x.1.1, continuous_subtype_val.comp continuous_fst⟩
  else
    BoundedContinuousFunction.mkOfCompact ⟨fun x => x.2.1, continuous_subtype_val.comp continuous_snd⟩

@[simp] theorem coord_zero (M : ℝ) (x : Box M) : coordinates M 0 x = x.1.1 := by
  simp [coordinates]

@[simp] theorem coord_one (M : ℝ) (x : Box M) : coordinates M 1 x = x.2.1 := by
  simp [coordinates]

theorem coord_separate (M : ℝ) (x y : Box M) (h : x ≠ y) :
    ∃ i, coordinates M i x ≠ coordinates M i y := by
  by_contra hn
  push Not at hn
  apply h
  apply Prod.ext <;> apply Subtype.ext
  · simpa using hn 0
  · simpa using hn 1

theorem coord_nonneg (M : ℝ) (i : Fin 2) (x : Box M) :
    0 ≤ coordinates M i x := by
  fin_cases i
  · simpa using x.1.2.1
  · simpa using x.2.2.1

/-- An ordered pair of ordinary mixed Poisson count laws determines
the bivariate integrated-intensity law on a common bounded box. -/
theorem same_box_law_of_counts (M : ℝ) (μ ν : Measure (Box M))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ d : Fin 2 →₀ ℕ,
      OracleMoments.mixedCountMass (coordinates M) μ d =
      OracleMoments.mixedCountMass (coordinates M) ν d) :
    μ = ν := by
  exact OracleMoments.measure_eq_of_mixed_poisson_counts
    (coordinates M) (coord_separate M) (coord_nonneg M) μ ν h

theorem same_joint_law_of_counts (M : ℝ) (μ ν : Measure (Box M))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ d : Fin 2 →₀ ℕ,
      OracleMoments.mixedCountMass (coordinates M) μ d =
      OracleMoments.mixedCountMass (coordinates M) ν d) :
    μ.map (jointPoint M) = ν.map (jointPoint M) := by
  rw [same_box_law_of_counts M μ ν h]

/-- The two-bin count law identifies a common unknown-state calibration
and actual directed conditional row measures from raw slice laws of
the literal bivariate integrated-intensity distribution. -/
theorem actual_rows_eq_of_count_pairs {I J : Type*}
    (M : ℝ) (μ ν : Measure (Box M)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hcounts : ∀ d : Fin 2 →₀ ℕ,
      OracleMoments.mixedCountMass (coordinates M) μ d =
      OracleMoments.mixedCountMass (coordinates M) ν d)
    (a b : I → ℝ) (c d : J → ℝ)
    (ha : Function.Injective a) (hc : Function.Injective c)
    (hMarginalμ : ∀ x, (μ.map (jointPoint M)).map Prod.fst {x} ≠ 0 ↔ ∃ i, a i = x)
    (hMarginalν : ∀ x, (ν.map (jointPoint M)).map Prod.fst {x} ≠ 0 ↔ ∃ j, c j = x)
    (p r : I → Measure ℝ) (p' r' : J → Measure ℝ)
    (hrawμ : ∀ i, OracleAssembly.verticalRaw (μ.map (jointPoint M)) (a i) =
      ((μ.map (jointPoint M)).map Prod.fst {a i}) • p i)
    (hrawν : ∀ j, OracleAssembly.verticalRaw (ν.map (jointPoint M)) (c j) =
      ((ν.map (jointPoint M)).map Prod.fst {c j}) • p' j)
    (hrowμ : ∀ i y, p i {y} ≠ 0 ↔ b i = y)
    (hrowν : ∀ j y, p' j {y} ≠ 0 ↔ d j = y)
    (hbackμ : ∀ i, OracleAssembly.horizontalRaw (μ.map (jointPoint M)) (b i) =
      ((μ.map (jointPoint M)).map Prod.snd {b i}) • r i)
    (hbackν : ∀ j, OracleAssembly.horizontalRaw (ν.map (jointPoint M)) (d j) =
      ((ν.map (jointPoint M)).map Prod.snd {d j}) • r' j) :
    ∃ e : I ≃ J, ∀ i, a i = c (e i) ∧ b i = d (e i) ∧
      p i = p' (e i) ∧ r i = r' (e i) := by
  exact OracleAssembly.actual_rows_eq (μ.map (jointPoint M)) (ν.map (jointPoint M))
    (same_joint_law_of_counts M μ ν hcounts) a b c d ha hc hMarginalμ hMarginalν
    p r p' r' hrawμ hrawν hrowμ hrowν hbackμ hbackν

#print axioms actual_rows_eq_of_count_pairs
#print axioms same_box_law_of_counts
#print axioms same_joint_law_of_counts
end
end OracleBox



open MeasureTheory Set
open scoped ENNReal
namespace OracleAssembly
noncomputable section

/-- The physical constant-path atomic classification of each starting
state and ending state implies the first marginalized end-state atoms. -/
theorem weightedEnd_atoms {I : Type*} [Fintype I]
    (alpha : I → ℝ≥0∞) (H : I → I → Measure ℝ) (a : I → ℝ)
    (hα : ∀ i, alpha i ≠ 0)
    (hH : ∀ i j x, H i j {x} ≠ 0 ↔ i = j ∧ a i = x) :
    ∀ j x, weightedEnd alpha H j {x} ≠ 0 ↔ a j = x := by
  classical
  intro j x
  rw [weightedEnd, Measure.sum_apply _ (measurableSet_singleton _)]
  simp only [ne_eq, tsum_eq_zero_iff]
  push Not
  constructor
  · rintro ⟨i,hi⟩
    have hi' : H i j {x} ≠ 0 := by
      intro hz
      apply hi
      simp [smul_apply, smul_eq_mul, hz]
    obtain ⟨rfl,he⟩ := (hH i j x).mp hi'
    exact he
  · intro hj
    refine ⟨j,?_⟩
    rw [smul_apply, smul_eq_mul]
    exact mul_ne_zero (hα j) ((hH j j x).mpr ⟨rfl,hj⟩)

theorem weightedEnd_atom_mass {I : Type*} [Fintype I]
    (alpha : I → ℝ≥0∞) (H : I → I → Measure ℝ) (a : I → ℝ)
    (hH : ∀ i j x, H i j {x} ≠ 0 ↔ i = j ∧ a i = x)
    (j : I) :
    weightedEnd alpha H j {a j} = alpha j * H j j {a j} := by
  classical
  rw [weightedEnd, Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single j]
  · rw [smul_apply, smul_eq_mul]
  · intro i hi
    have hz : H i j {a j} = 0 := by
      by_contra hn
      exact hi ((hH i j _).mp hn).1
    simp [smul_apply, smul_eq_mul, hz]

#print axioms weightedEnd_atoms
#print axioms weightedEnd_atom_mass


theorem verticalRaw_twoBinLaw {I : Type*} (F G : I → Measure ℝ)
    [∀ i, SFinite (G i)] (x : ℝ) :
    verticalRaw (twoBinLaw F G) x = Measure.sum fun i => F i {x} • G i := by
  ext s hs
  rw [verticalRaw_apply _ _ _ hs]
  have hset : Prod.snd ⁻¹' s ∩ Prod.fst ⁻¹' {x} = ({x} : Set ℝ) ×ˢ s := by
    ext p
    simp [and_comm]
  rw [hset, twoBinLaw, Measure.sum_apply _ ((measurableSet_singleton x).prod hs),
    Measure.sum_apply _ hs]
  simp only [Measure.prod_prod, smul_apply, smul_eq_mul]

theorem horizontalRaw_twoBinLaw {I : Type*} (F G : I → Measure ℝ)
    [∀ i, SFinite (G i)] (y : ℝ) :
    horizontalRaw (twoBinLaw F G) y = Measure.sum fun i => G i {y} • F i := by
  ext s hs
  rw [horizontalRaw_apply _ _ _ hs]
  have hset : Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' {y} = s ×ˢ ({y} : Set ℝ) := by
    ext p
    simp
  rw [hset, twoBinLaw, Measure.sum_apply _ (hs.prod (measurableSet_singleton y)),
    Measure.sum_apply _ hs]
  simp only [Measure.prod_prod, smul_apply, smul_eq_mul, mul_comm]

/-- A first-bin atom occurs precisely at one of the calibrations when
the boundary-state submeasure F i has atoms only at its own label. -/
theorem first_marginal_atoms {I : Type*} [Fintype I] (F G : I → Measure ℝ)
    [∀ i, SFinite (G i)] (a : I → ℝ)
    (hprob : ∀ i, G i univ = 1)
    (hF : ∀ i x, F i {x} ≠ 0 ↔ a i = x) :
    ∀ x, (twoBinLaw F G).map Prod.fst {x} ≠ 0 ↔ ∃ i, a i = x := by
  classical
  intro x
  rw [← verticalRaw_mass, verticalRaw_twoBinLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [ne_eq, tsum_eq_zero_iff]
  push Not
  simp [smul_apply, smul_eq_mul, hprob, hF]

/-- Raw vertical slice at the first-bin atom is exactly the
corresponding second-bin row multiplied by the actual no-jump mass. -/
theorem verticalRaw_at_label {I : Type*} [Fintype I] (F G : I → Measure ℝ)
    [∀ i, SFinite (G i)] (a : I → ℝ) (ha : Function.Injective a)
    (hF : ∀ i x, F i {x} ≠ 0 ↔ a i = x)
    (i : I) :
    verticalRaw (twoBinLaw F G) (a i) = F i {a i} • G i := by
  rw [verticalRaw_twoBinLaw]
  ext s hs
  rw [Measure.sum_apply _ hs, tsum_eq_single i]
  intro j hj
  have hj0 : F j {a i} = 0 := by
    by_contra hn
    exact hj (ha ((hF j (a i)).mp hn))
  simp [hj0]

/-- Raw horizontal slice at the second-bin atom is the corresponding
first-bin end-state submeasure times the second no-jump factor. -/
theorem horizontalRaw_at_label {I : Type*} [Fintype I] (F G : I → Measure ℝ)
    [∀ i, SFinite (G i)] (b : I → ℝ) (hb : Function.Injective b)
    (hG : ∀ i y, G i {y} ≠ 0 ↔ b i = y)
    (i : I) :
    horizontalRaw (twoBinLaw F G) (b i) = G i {b i} • F i := by
  rw [horizontalRaw_twoBinLaw]
  ext s hs
  rw [Measure.sum_apply _ hs, tsum_eq_single i]
  intro j hj
  have hj0 : G j {b i} = 0 := by
    by_contra hn
    exact hj (hb ((hG j (b i)).mp hn))
  simp [hj0]

theorem verticalRaw_actual_mass {I : Type*} [Fintype I] (F G : I → Measure ℝ)
    [∀ i, SFinite (G i)] (a : I → ℝ) (ha : Function.Injective a)
    (hF : ∀ i x, F i {x} ≠ 0 ↔ a i = x)
    (hprob : ∀ i, G i univ = 1) (i : I) :
    (twoBinLaw F G).map Prod.fst {a i} = F i {a i} := by
  rw [← verticalRaw_mass, verticalRaw_at_label F G a ha hF, smul_apply, smul_eq_mul,
    hprob, mul_one]

theorem verticalRaw_actual_row {I : Type*} [Fintype I] (F G : I → Measure ℝ)
    [∀ i, SFinite (G i)] (a : I → ℝ) (ha : Function.Injective a)
    (hF : ∀ i x, F i {x} ≠ 0 ↔ a i = x)
    (hprob : ∀ i, G i univ = 1) (i : I) :
    verticalRaw (twoBinLaw F G) (a i) =
      ((twoBinLaw F G).map Prod.fst {a i}) • G i := by
  rw [verticalRaw_actual_mass F G a ha hF hprob, verticalRaw_at_label F G a ha hF]

/-- If the first end-state submeasure is its actual boundary mass times
a reverse conditional probability law, the horizontal normalization
is exactly that law. This is an identity of measures, not densities. -/
theorem horizontalRaw_actual_row {I : Type*} [Fintype I] (F G R : I → Measure ℝ)
    [∀ i, SFinite (G i)] (b : I → ℝ) (hb : Function.Injective b)
    (hG : ∀ i y, G i {y} ≠ 0 ↔ b i = y)
    (_hprob : ∀ i, R i univ = 1) (hrev : ∀ i, F i = F i univ • R i) (i : I) :
    horizontalRaw (twoBinLaw F G) (b i) =
      ((twoBinLaw F G).map Prod.snd {b i}) • R i := by
  have hm : (twoBinLaw F G).map Prod.snd {b i} = G i {b i} * F i univ := by
    rw [← horizontalRaw_mass, horizontalRaw_at_label F G b hb hG,
      smul_apply, smul_eq_mul]
  rw [horizontalRaw_at_label F G b hb hG, hm]
  nth_rw 1 [hrev i]
  rw [smul_smul]

#print axioms verticalRaw_twoBinLaw
#print axioms horizontalRaw_twoBinLaw
#print axioms first_marginal_atoms
#print axioms verticalRaw_actual_row
#print axioms horizontalRaw_actual_row

/-- Forward conditional laws alone, without any stationary or reverse
conditional hypothesis. -/
theorem actual_forward_rows_eq {I J : Type*}
    (μ ν : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (heq : μ = ν)
    (a b : I → ℝ) (c d : J → ℝ)
    (ha : Function.Injective a) (hc : Function.Injective c)
    (hMarginalμ : ∀ x, μ.map Prod.fst {x} ≠ 0 ↔ ∃ i, a i = x)
    (hMarginalν : ∀ x, ν.map Prod.fst {x} ≠ 0 ↔ ∃ j, c j = x)
    (p : I → Measure ℝ) (p' : J → Measure ℝ)
    (hrawμ : ∀ i, verticalRaw μ (a i) = (μ.map Prod.fst {a i}) • p i)
    (hrawν : ∀ j, verticalRaw ν (c j) = (ν.map Prod.fst {c j}) • p' j)
    (hrowμ : ∀ i y, p i {y} ≠ 0 ↔ b i = y)
    (hrowν : ∀ j y, p' j {y} ≠ 0 ↔ d j = y) :
    ∃ e : I ≃ J, ∀ i, a i = c (e i) ∧ b i = d (e i) ∧ p i = p' (e i) := by
  have hGraphμ := joint_atom_graph_of_rows μ a b hMarginalμ p hrawμ hrowμ
  have hGraphν := joint_atom_graph_of_rows ν c d hMarginalν p' hrawν hrowν
  obtain ⟨e,he⟩ := rows_eq_of_joint_atom_graph μ ν heq a b c d ha hc hGraphμ hGraphν
  refine ⟨e,fun i => ⟨(he i).1,(he i).2.1,?_⟩⟩
  have hp := verticalLaw_eq_row μ (a i) (μ.map Prod.fst {a i})
    ((hMarginalμ _).mpr ⟨i,rfl⟩) (measure_ne_top _ _) (p i) rfl (hrawμ i)
  have hp' := verticalLaw_eq_row ν (c (e i)) (ν.map Prod.fst {c (e i)})
    ((hMarginalν _).mpr ⟨e i,rfl⟩) (measure_ne_top _ _) (p' (e i)) rfl (hrawν (e i))
  exact hp.symm.trans ((he i).2.2.1.trans hp')

/-- Actual product boundary law plus one-bin atom identities already
recover the labels and forward conditional laws, without assuming
any raw-slice formula. -/
theorem forward_rows_eq_of_twoBinLaw {I J : Type*} [Fintype I] [Fintype J]
    (F G : I → Measure ℝ) (F' G' : J → Measure ℝ)
    [∀ i, SFinite (G i)] [∀ j, SFinite (G' j)]
    [IsFiniteMeasure (twoBinLaw F G)] [IsFiniteMeasure (twoBinLaw F' G')]
    (heq : twoBinLaw F G = twoBinLaw F' G')
    (a b : I → ℝ) (c d : J → ℝ)
    (ha : Function.Injective a) (hc : Function.Injective c)
    (hF : ∀ i x, F i {x} ≠ 0 ↔ a i = x)
    (hF' : ∀ j x, F' j {x} ≠ 0 ↔ c j = x)
    (hG : ∀ i y, G i {y} ≠ 0 ↔ b i = y)
    (hG' : ∀ j y, G' j {y} ≠ 0 ↔ d j = y)
    (hp : ∀ i, G i univ = 1) (hp' : ∀ j, G' j univ = 1) :
    ∃ e : I ≃ J, ∀ i, a i = c (e i) ∧ b i = d (e i) ∧ G i = G' (e i) := by
  exact actual_forward_rows_eq _ _ heq a b c d ha hc
    (first_marginal_atoms F G a hp hF) (first_marginal_atoms F' G' c hp' hF')
    G G' (verticalRaw_actual_row F G a ha hF hp)
    (verticalRaw_actual_row F' G' c hc hF' hp') hG hG'

#print axioms actual_forward_rows_eq
#print axioms forward_rows_eq_of_twoBinLaw


end
end OracleAssembly



open MeasureTheory Set
open scoped ENNReal
namespace OracleBox
noncomputable section
theorem jointPoint_embedding (M : ℝ) : MeasurableEmbedding (jointPoint M) :=
  (MeasurableEmbedding.subtype_coe measurableSet_Icc).prodMap
    (MeasurableEmbedding.subtype_coe measurableSet_Icc)

theorem jointPoint_range (M : ℝ) :
    range (jointPoint M) = (Set.Icc (0 : ℝ) M) ×ˢ (Set.Icc (0 : ℝ) M) := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p.1.2,p.2.2⟩
  · intro h
    exact ⟨(⟨x.1,h.1⟩,⟨x.2,h.2⟩),rfl⟩


theorem realCountMass_map (M : ℝ) (μ : Measure (Box M)) (d : Fin 2 →₀ ℕ) :
    realCountMass (μ.map (jointPoint M)) d =
      OracleMoments.mixedCountMass (coordinates M) μ d := by
  unfold realCountMass OracleMoments.mixedCountMass
  rw [(jointPoint_embedding M).integral_map]
  apply integral_congr_ae
  filter_upwards with x
  rw [OracleMoments.count_kernel_product]
  simp [Fin.prod_univ_two, jointPoint, div_mul_div_comm]

/-- An actual real-valued joint latent measure supported in a bounded
nonnegative rectangle is recovered from the literal joint Poisson count
formula, without an assumed pre-existing compact-box realization. -/
theorem real_joint_eq_of_counts (M : ℝ) (μ ν : Measure (ℝ × ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ (Set.Icc (0 : ℝ) M) ×ˢ (Set.Icc (0 : ℝ) M))
    (hν : ∀ᵐ x ∂ν, x ∈ (Set.Icc (0 : ℝ) M) ×ˢ (Set.Icc (0 : ℝ) M))
    (hcount : ∀ d : Fin 2 →₀ ℕ, realCountMass μ d = realCountMass ν d) :
    μ = ν := by
  have hmapμ : (μ.comap (jointPoint M)).map (jointPoint M) = μ := by
    rw [(jointPoint_embedding M).map_comap, jointPoint_range,
      Measure.restrict_eq_self_of_ae_mem hμ]
  have hmapν : (ν.comap (jointPoint M)).map (jointPoint M) = ν := by
    rw [(jointPoint_embedding M).map_comap, jointPoint_range,
      Measure.restrict_eq_self_of_ae_mem hν]
  have hbox := same_joint_law_of_counts M (μ.comap (jointPoint M)) (ν.comap (jointPoint M))
    (fun d => by rw [← realCountMass_map, ← realCountMass_map, hmapμ, hmapν, hcount])
  simpa [hmapμ,hmapν] using hbox

#print axioms real_joint_eq_of_counts
#print axioms realCountMass_map


end
end OracleBox


open MeasureTheory Set Filter
open scoped BigOperators
namespace OracleCTMC


theorem measurable_simplex (k : ℕ) (t : ℝ) : MeasurableSet (simplex k t) := by
  have heq : simplex k t = (⋂ i : Fin k, {u : Fin k → ℝ | 0 < u i}) ∩ {u | ∑ i, u i < t} := by
    ext u
    simp [simplex]
  rw [heq]
  exact (MeasurableSet.iInter (fun i => measurableSet_lt measurable_const (measurable_pi_apply i))).inter
    (measurableSet_lt (by fun_prop) measurable_const)

theorem simplex_subset_cube (k : ℕ) (t : ℝ) :
    simplex k t ⊆ Icc (fun _ => 0) (fun _ => t) := by
  intro u hu
  refine ⟨fun i => (hu.1 i).le, fun i => ?_⟩
  exact ((Finset.single_le_sum (fun j _ => (hu.1 j).le) (Finset.mem_univ i)).trans hu.2.le)

theorem simplex_finite (k : ℕ) (t : ℝ) : volume (simplex k t) < ⊤ :=
  (measure_mono (simplex_subset_cube k t)).trans_lt isCompact_Icc.measure_lt_top

noncomputable def simplexIndicator (k : ℕ) (t : ℝ) : (Fin k → ℝ) → ℝ :=
  (simplex k t).indicator (fun _ => 1)

theorem simplexIndicator_integrable (k : ℕ) (t : ℝ) :
    Integrable (simplexIndicator k t) volume := by
  unfold simplexIndicator
  exact (integrable_indicator_iff (measurable_simplex k t)).mpr
    (integrableOn_const (simplex_finite k t).ne)

theorem simplexIndicator_split (k : ℕ) (t x : ℝ) (u : Fin k → ℝ) :
    simplexIndicator (k+1) t (Fin.cons x u) =
    (Ioi (0:ℝ)).indicator (fun _ => simplexIndicator k (t-x) u) x := by
  have h : Fin.cons x u ∈ simplex (k+1) t ↔ x > 0 ∧ u ∈ simplex k (t-x) := by
    simp only [simplex, mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ]
    constructor
    · rintro ⟨⟨hx,hu⟩,hs⟩
      exact ⟨hx,hu,by linarith⟩
    · rintro ⟨hx,hu,hs⟩
      exact ⟨⟨hx,hu⟩,by linarith⟩
  unfold simplexIndicator
  by_cases hx : 0 < x <;> by_cases hu : u ∈ simplex k (t-x) <;>
    simp [h,hx,hu,indicator]

theorem simplexIndicator_nonpos (k : ℕ) (t : ℝ) (ht : t ≤ 0) :
    simplexIndicator k t = 0 := by
  funext u
  have h : u ∉ simplex k t := by
    intro hu
    have hs : 0 ≤ ∑ i, u i := Finset.sum_nonneg (fun i _ => (hu.1 i).le)
    linarith [hu.2]
  simp [simplexIndicator, indicator_of_notMem h]

theorem simplex_integral_recurrence (k : ℕ) (t : ℝ) :
    (∫ u, simplexIndicator (k+1) t u) =
    ∫ x in Ioo (0:ℝ) t, (∫ u, simplexIndicator k (t-x) u) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm _
  rw [← he.integral_comp' (simplexIndicator (k+1) t)]
  have hi : Integrable (fun p : ℝ × (Fin k → ℝ) => simplexIndicator (k+1) t (e p)) volume :=
    he.integrable_comp_of_integrable (simplexIndicator_integrable (k+1) t)
  rw [Measure.volume_eq_prod ℝ (Fin k → ℝ)]
  rw [integral_prod _ hi]
  rw [← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards [] with x
  have heval (u : Fin k → ℝ) : e (x,u) = Fin.cons x u := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  by_cases hx : x ∈ Ioo (0:ℝ) t
  · simp only [indicator_of_mem hx]
    apply integral_congr_ae
    filter_upwards [] with u
    rw [heval, simplexIndicator_split]
    exact indicator_of_mem (show x ∈ Ioi (0:ℝ) from hx.1) _
  · rw [indicator_of_notMem hx]
    by_cases hp : 0 < x
    · have ht : t-x ≤ 0 := by
        by_contra! ht
        exact hx ⟨hp,by linarith⟩
      simp only [heval, simplexIndicator_split, simplexIndicator_nonpos k (t-x) ht]
      simp
    · simp only [heval,simplexIndicator_split]
      simp [indicator_of_notMem (show x ∉ Ioi (0:ℝ) from hp)]

theorem simplex_integral (k : ℕ) (t : ℝ) (ht : 0 < t) :
    (∫ u, simplexIndicator k t u) = t^k / (k.factorial : ℝ) := by
  induction k generalizing t with
  | zero =>
      have h : simplex 0 t = univ := by ext u; simp [simplex,ht]
      simp [simplexIndicator,h,measureReal_def]
      rw [volume_pi]
      simp
  | succ k ih =>
      rw [simplex_integral_recurrence]
      have hcongr : (∫ x in Ioo (0:ℝ) t, (∫ u, simplexIndicator k (t-x) u)) =
          ∫ x in Ioo (0:ℝ) t, (t-x)^k / (k.factorial : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro x hx
        exact ih (t-x) (by linarith [hx.2])
      rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
          intervalIntegral.integral_div]
      rw [intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x ^ k), sub_self, sub_zero, integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      have hk : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp

end OracleCTMC
#print axioms OracleCTMC.simplex_integral

open MeasureTheory Set
open scoped ENNReal
namespace OracleAffineSlice
theorem affine_map_volume (c d : ℝ) (hc : c ≠ 0) :
    Measure.map (fun x : ℝ => c*x+d) volume = ENNReal.ofReal (|c|⁻¹) • volume := by
  have hscale : Measure.map (fun x : ℝ => c*x) volume =
      ENNReal.ofReal (|c|⁻¹) • volume := by
    simpa [smul_eq_mul, Module.finrank_self, abs_inv] using
      (Measure.map_addHaar_smul (E := ℝ) (volume : Measure ℝ) hc)
  rw [show (fun x : ℝ => c*x+d) = (fun y : ℝ => y+d) ∘ (fun x => c*x) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), hscale, Measure.map_smul _ (by fun_prop),
      map_add_right_eq_self]

theorem affine_interval_preimage (c d S x : ℝ) (hc : c ≠ 0) (hS : 0 ≤ S) :
    x ∈ Ioo (0:ℝ) S ↔ c*x+d ∈ Ioo (min d (c*S+d)) (max d (c*S+d)) := by
  rcases lt_or_gt_of_ne hc with h | h
  · have hle : c*S+d ≤ d := by nlinarith [mul_nonpos_of_nonpos_of_nonneg h.le hS]
    rw [min_eq_right hle, max_eq_left hle]
    change (0 < x ∧ x < S) ↔ (c*S+d < c*x+d ∧ c*x+d < d)
    constructor
    · intro hx
      exact ⟨by nlinarith [mul_lt_mul_of_neg_left hx.2 h], by nlinarith [mul_neg_of_neg_of_pos h hx.1]⟩
    · intro hx
      constructor
      · by_contra! hh
        nlinarith [mul_nonneg_of_nonpos_of_nonpos h.le hh]
      · by_contra! hh
        nlinarith [mul_le_mul_of_nonpos_left hh h.le]
  · have hle : d ≤ c*S+d := by nlinarith [mul_nonneg h.le hS]
    rw [min_eq_left hle, max_eq_right hle]
    change (0 < x ∧ x < S) ↔ (d < c*x+d ∧ c*x+d < c*S+d)
    constructor
    · intro hx
      exact ⟨by linarith [mul_pos h hx.1], by linarith [mul_lt_mul_of_pos_left hx.2 h]⟩
    · intro hx
      constructor
      · by_contra! hh
        nlinarith [mul_nonpos_of_nonneg_of_nonpos h.le hh]
      · by_contra! hh
        nlinarith [mul_le_mul_of_nonneg_left hh h.le]

theorem affine_interval_map (c d S : ℝ) (hc : c ≠ 0) (hS : 0 ≤ S) :
    Measure.map (fun x : ℝ => c*x+d) (volume.restrict (Ioo (0:ℝ) S)) =
      ENNReal.ofReal (|c|⁻¹) • volume.restrict (Ioo (min d (c*S+d)) (max d (c*S+d))) := by
  ext A hA
  rw [Measure.map_apply (by fun_prop) hA, smul_apply, Measure.restrict_apply hA]
  rw [Measure.restrict_apply ((show Measurable (fun x : ℝ => c*x+d) from by fun_prop) hA)]
  have hset : (fun x : ℝ => c*x+d) ⁻¹' A ∩ Ioo (0:ℝ) S =
      (fun x : ℝ => c*x+d) ⁻¹' (A ∩ Ioo (min d (c*S+d)) (max d (c*S+d))) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, affine_interval_preimage c d S x hc hS]
  rw [hset, ← Measure.map_apply (by fun_prop) (hA.inter measurableSet_Ioo),
      affine_map_volume c d hc, smul_apply]
end OracleAffineSlice
#print axioms OracleAffineSlice.affine_map_volume
#print axioms OracleAffineSlice.affine_interval_map

open MeasureTheory Set
open scoped ENNReal
namespace OracleMoving
variable {E : Type*} [MeasurableSpace E]
def intervalSet (a b : E → ℝ) : Set (E × ℝ) := {p | a p.1 < p.2 ∧ p.2 < b p.1}
theorem measurable_intervalSet (a b : E → ℝ) (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet (intervalSet a b) := by
  have h : intervalSet a b = {p : E × ℝ | a p.1 < p.2} ∩ {p | p.2 < b p.1} := rfl
  rw [h]
  exact (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (hb.comp measurable_fst))

/-- Tonelli transfer of a mixture of length measures over moving intervals
to an actual vertical-section density. No integrability assumption. -/
theorem interval_mix (μ : Measure E) [SigmaFinite μ] (a b : E → ℝ)
    (ha : Measurable a) (hb : Measurable b) (A : Set ℝ) (hA : MeasurableSet A) :
    (∫⁻ u, volume (Ioo (a u) (b u) ∩ A) ∂μ) =
      ∫⁻ x in A, μ {u | a u < x ∧ x < b u} := by
  let C := intervalSet a b ∩ Prod.snd ⁻¹' A
  have hC : MeasurableSet C :=
    (measurable_intervalSet a b ha hb).inter (measurable_snd hA)
  calc
    _ = (μ.prod volume) C := by
      rw [Measure.prod_apply hC]
      congr 1
    _ = _ := by
      rw [Measure.prod_apply_symm hC, ← lintegral_indicator hA]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
        congr 1
        ext u
        simp [C,intervalSet,hx]
      · rw [indicator_of_notMem hx]
        have hset : (fun u : E => (u,x)) ⁻¹' C = ∅ := by
          ext u
          simp [C,intervalSet,hx]
        rw [hset,measure_empty]
end OracleMoving
#print axioms OracleMoving.interval_mix

namespace OracleSimplexDensity
open MeasureTheory Set Filter
open scoped ENNReal
/-- Remove one chosen free hold coordinate; the remaining positive simplex
supports a moving affine interval. Its pushforward is exactly a density, not
just a collection of moments. -/
theorem simplex_affine_pushforward (m : ℕ) (p : Fin (m+1)) (t c : ℝ)
    (hc : c ≠ 0) (d : (Fin m → ℝ) → ℝ) (hd : Measurable d)
    (g : (Fin (m+1) → ℝ) → ℝ) (hg : Measurable g)
    (hchart : ∀ h u, g (Fin.insertNth (α := fun _ : Fin (m+1) => ℝ) p h u) = c*h+d u) :
    Measure.map g (volume.restrict (OracleCTMC.simplex (m+1) t)) =
      volume.withDensity (fun x =>
        ENNReal.ofReal (|c|⁻¹) *
        (volume.restrict (OracleCTMC.simplex m t))
         {u | min (d u) (c*(t-∑ j, u j)+d u) < x ∧
              x < max (d u) (c*(t-∑ j, u j)+d u)}) := by
  classical
  let L := fun u : Fin m → ℝ => min (d u) (c*(t-∑ j, u j)+d u)
  let U := fun u : Fin m → ℝ => max (d u) (c*(t-∑ j, u j)+d u)
  let ν := volume.restrict (OracleCTMC.simplex m t)
  have hL : Measurable L := by unfold L; fun_prop
  have hU : Measurable U := by unfold U; fun_prop
  ext A hA
  rw [Measure.map_apply hg hA, Measure.restrict_apply (hg hA), withDensity_apply _ hA]
  change volume (g ⁻¹' A ∩ OracleCTMC.simplex (m+1) t) =
    ∫⁻ x in A, ENNReal.ofReal (|c|⁻¹) * ν {u | L u < x ∧ x < U u}
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) p).symm
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) p).symm _
  rw [← he.measure_preimage (((hg hA).inter (OracleCTMC.measurable_simplex _ _)).nullMeasurableSet)]
  rw [Measure.volume_eq_prod ℝ (Fin m → ℝ)]
  rw [Measure.prod_apply_symm (e.measurable ((hg hA).inter (OracleCTMC.measurable_simplex _ _)))]
  have hsection (u : Fin m → ℝ) :
      (fun h : ℝ => (h,u)) ⁻¹' (e ⁻¹' (g ⁻¹' A ∩ OracleCTMC.simplex (m+1) t)) =
      if u ∈ OracleCTMC.simplex m t then
        (fun h : ℝ => c*h+d u) ⁻¹' A ∩ Ioo (0:ℝ) (t-∑ j, u j)
      else ∅ := by
    ext h
    have heval : e (h,u) = Fin.insertNth (α := fun _ : Fin (m+1) => ℝ) p h u := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have hs : Fin.insertNth (α := fun _ : Fin (m+1) => ℝ) p h u ∈ OracleCTMC.simplex (m+1) t ↔
        u ∈ OracleCTMC.simplex m t ∧ h ∈ Ioo (0:ℝ) (t-∑ j,u j) := by
      simp only [OracleCTMC.simplex, mem_ofPred_eq, Fin.sum_univ_succAbove _ p,
        Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mem_Ioo]
      have hPos : (∀ j, 0 < Fin.insertNth (α := fun _ : Fin (m+1) => ℝ) p h u j) ↔ 0 < h ∧ ∀ j, 0 < u j :=
        ⟨fun hh => ⟨by simpa using hh p, fun j => by simpa using hh (p.succAbove j)⟩,
          fun hh j => p.succAboveCases (by simpa using hh.1) (fun i => by simpa using hh.2 i) j⟩
      rw [hPos]
      constructor
      · rintro ⟨⟨hp,hu⟩,hs⟩; exact ⟨⟨hu,by linarith⟩,hp,by linarith⟩
      · rintro ⟨⟨hu,_⟩,hp,hs⟩; exact ⟨⟨hp,hu⟩,by linarith⟩
    simp only [mem_preimage, mem_inter_iff, heval, hchart, hs]
    by_cases hu : u ∈ OracleCTMC.simplex m t <;> simp [hu]
  simp_rw [hsection]
  have hinner : ∀ u : Fin m → ℝ, u ∈ OracleCTMC.simplex m t →
      volume ((fun h : ℝ => c*h+d u) ⁻¹' A ∩ Ioo (0:ℝ) (t-∑ j,u j)) =
      ENNReal.ofReal (|c|⁻¹) * volume (Ioo (L u) (U u) ∩ A) := by
    intro u hu
    have hh : 0 ≤ t-∑ j,u j := (sub_pos.mpr hu.2).le
    have ht := congrArg (fun M : Measure ℝ => M A)
        (OracleAffineSlice.affine_interval_map c (d u) (t-∑ j,u j) hc hh)
    rw [Measure.map_apply (by fun_prop) hA, Measure.restrict_apply ((show Measurable (fun h : ℝ => c*h+d u) from by fun_prop) hA),
      smul_apply, smul_eq_mul, Measure.restrict_apply hA] at ht
    simpa [L,U,inter_comm] using ht
  have hrew : (fun u : Fin m → ℝ => volume
     (if u ∈ OracleCTMC.simplex m t then
        (fun h : ℝ => c*h+d u) ⁻¹' A ∩ Ioo (0:ℝ) (t-∑ j, u j) else ∅)) =
      (OracleCTMC.simplex m t).indicator (fun u => ENNReal.ofReal (|c|⁻¹) * volume (Ioo (L u) (U u) ∩ A)) := by
    funext u
    by_cases hu : u ∈ OracleCTMC.simplex m t
    · simp [hu,hinner u hu]
    · simp [hu]
  rw [hrew, lintegral_indicator (OracleCTMC.measurable_simplex m t)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, OracleMoving.interval_mix ν L U hL hU A hA,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
end OracleSimplexDensity
#print axioms OracleSimplexDensity.simplex_affine_pushforward

open MeasureTheory Set
open scoped ENNReal
namespace OracleMovingHalf
variable {E : Type*} [MeasurableSpace E]
def intervalSet (a b : E → ℝ) : Set (E × ℝ) := {p | a p.1 < p.2 ∧ p.2 ≤ b p.1}
theorem measurable_intervalSet (a b : E → ℝ) (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet (intervalSet a b) := by
  have h : intervalSet a b = {p : E × ℝ | a p.1 < p.2} ∩ {p | p.2 ≤ b p.1} := rfl
  rw [h]
  exact (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hb.comp measurable_fst))

/-- Tonelli transfer of a mixture of length measures over moving intervals
to an actual vertical-section density. No integrability assumption. -/
theorem interval_mix (μ : Measure E) [SigmaFinite μ] (a b : E → ℝ)
    (ha : Measurable a) (hb : Measurable b) (A : Set ℝ) (hA : MeasurableSet A) :
    (∫⁻ u, volume (Ioc (a u) (b u) ∩ A) ∂μ) =
      ∫⁻ x in A, μ {u | a u < x ∧ x ≤ b u} := by
  let C := intervalSet a b ∩ Prod.snd ⁻¹' A
  have hC : MeasurableSet C :=
    (measurable_intervalSet a b ha hb).inter (measurable_snd hA)
  calc
    _ = (μ.prod volume) C := by
      rw [Measure.prod_apply hC]
      congr 1
    _ = _ := by
      rw [Measure.prod_apply_symm hC, ← lintegral_indicator hA]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
        congr 1
        ext u
        simp [C,intervalSet,hx]
      · rw [indicator_of_notMem hx]
        have hset : (fun u : E => (u,x)) ⁻¹' C = ∅ := by
          ext u
          simp [C,intervalSet,hx]
        rw [hset,measure_empty]
end OracleMovingHalf
#print axioms OracleMovingHalf.interval_mix

namespace OracleSimplexDensityHalf
open MeasureTheory Set Filter
open scoped ENNReal
/-- Remove one chosen free hold coordinate; the remaining positive simplex
supports a moving affine interval. Its pushforward is exactly a density, not
just a collection of moments. -/
theorem simplex_affine_pushforward (m : ℕ) (p : Fin (m+1)) (t c : ℝ)
    (hc : c ≠ 0) (d : (Fin m → ℝ) → ℝ) (hd : Measurable d)
    (g : (Fin (m+1) → ℝ) → ℝ) (hg : Measurable g)
    (hchart : ∀ h u, g (Fin.insertNth (α := fun _ : Fin (m+1) => ℝ) p h u) = c*h+d u) :
    Measure.map g (volume.restrict (OracleCTMC.simplex (m+1) t)) =
      volume.withDensity (fun x =>
        ENNReal.ofReal (|c|⁻¹) *
        (volume.restrict (OracleCTMC.simplex m t))
         {u | min (d u) (c*(t-∑ j, u j)+d u) < x ∧
              x ≤ max (d u) (c*(t-∑ j, u j)+d u)}) := by
  classical
  let L := fun u : Fin m → ℝ => min (d u) (c*(t-∑ j, u j)+d u)
  let U := fun u : Fin m → ℝ => max (d u) (c*(t-∑ j, u j)+d u)
  let ν := volume.restrict (OracleCTMC.simplex m t)
  have hL : Measurable L := by unfold L; fun_prop
  have hU : Measurable U := by unfold U; fun_prop
  ext A hA
  rw [Measure.map_apply hg hA, Measure.restrict_apply (hg hA), withDensity_apply _ hA]
  change volume (g ⁻¹' A ∩ OracleCTMC.simplex (m+1) t) =
    ∫⁻ x in A, ENNReal.ofReal (|c|⁻¹) * ν {u | L u < x ∧ x ≤ U u}
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) p).symm
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) p).symm _
  rw [← he.measure_preimage (((hg hA).inter (OracleCTMC.measurable_simplex _ _)).nullMeasurableSet)]
  rw [Measure.volume_eq_prod ℝ (Fin m → ℝ)]
  rw [Measure.prod_apply_symm (e.measurable ((hg hA).inter (OracleCTMC.measurable_simplex _ _)))]
  have hsection (u : Fin m → ℝ) :
      (fun h : ℝ => (h,u)) ⁻¹' (e ⁻¹' (g ⁻¹' A ∩ OracleCTMC.simplex (m+1) t)) =
      if u ∈ OracleCTMC.simplex m t then
        (fun h : ℝ => c*h+d u) ⁻¹' A ∩ Ioo (0:ℝ) (t-∑ j, u j)
      else ∅ := by
    ext h
    have heval : e (h,u) = Fin.insertNth (α := fun _ : Fin (m+1) => ℝ) p h u := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have hs : Fin.insertNth (α := fun _ : Fin (m+1) => ℝ) p h u ∈ OracleCTMC.simplex (m+1) t ↔
        u ∈ OracleCTMC.simplex m t ∧ h ∈ Ioo (0:ℝ) (t-∑ j,u j) := by
      simp only [OracleCTMC.simplex, mem_ofPred_eq, Fin.sum_univ_succAbove _ p,
        Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mem_Ioo]
      have hPos : (∀ j, 0 < Fin.insertNth (α := fun _ : Fin (m+1) => ℝ) p h u j) ↔ 0 < h ∧ ∀ j, 0 < u j :=
        ⟨fun hh => ⟨by simpa using hh p, fun j => by simpa using hh (p.succAbove j)⟩,
          fun hh j => p.succAboveCases (by simpa using hh.1) (fun i => by simpa using hh.2 i) j⟩
      rw [hPos]
      constructor
      · rintro ⟨⟨hp,hu⟩,hs⟩; exact ⟨⟨hu,by linarith⟩,hp,by linarith⟩
      · rintro ⟨⟨hu,_⟩,hp,hs⟩; exact ⟨⟨hp,hu⟩,by linarith⟩
    simp only [mem_preimage, mem_inter_iff, heval, hchart, hs]
    by_cases hu : u ∈ OracleCTMC.simplex m t <;> simp [hu]
  simp_rw [hsection]
  have hinner : ∀ u : Fin m → ℝ, u ∈ OracleCTMC.simplex m t →
      volume ((fun h : ℝ => c*h+d u) ⁻¹' A ∩ Ioo (0:ℝ) (t-∑ j,u j)) =
      ENNReal.ofReal (|c|⁻¹) * volume (Ioc (L u) (U u) ∩ A) := by
    intro u hu
    have hh : 0 ≤ t-∑ j,u j := (sub_pos.mpr hu.2).le
    have htMap := OracleAffineSlice.affine_interval_map c (d u) (t-∑ j,u j) hc hh
    rw [restrict_Ioo_eq_restrict_Ioc (a := min (d u) (c*(t-∑ j,u j)+d u))
      (b := max (d u) (c*(t-∑ j,u j)+d u))] at htMap
    have ht := congrArg (fun M : Measure ℝ => M A) htMap
    rw [Measure.map_apply (by fun_prop) hA, Measure.restrict_apply ((show Measurable (fun h : ℝ => c*h+d u) from by fun_prop) hA),
      smul_apply, smul_eq_mul, Measure.restrict_apply hA] at ht
    simpa [L,U,inter_comm] using ht
  have hrew : (fun u : Fin m → ℝ => volume
     (if u ∈ OracleCTMC.simplex m t then
        (fun h : ℝ => c*h+d u) ⁻¹' A ∩ Ioo (0:ℝ) (t-∑ j, u j) else ∅)) =
      (OracleCTMC.simplex m t).indicator (fun u => ENNReal.ofReal (|c|⁻¹) * volume (Ioc (L u) (U u) ∩ A)) := by
    funext u
    by_cases hu : u ∈ OracleCTMC.simplex m t
    · simp [hu,hinner u hu]
    · simp [hu]
  rw [hrew, lintegral_indicator (OracleCTMC.measurable_simplex m t)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, OracleMovingHalf.interval_mix ν L U hL hU A hA,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
end OracleSimplexDensityHalf
#print axioms OracleSimplexDensityHalf.simplex_affine_pushforward

open scoped BigOperators
namespace OracleWordSlice
variable {S : Type*}

/-- f is the literal full state sequence of m+1 transitions, i.e. m+2 dwell
slots. The last is the residual. -/
def freeState (m : ℕ) (f : Fin (m+2) → S) (p : Fin (m+1)) := f p.castSucc
def finalState (m : ℕ) (f : Fin (m+2) → S) := f (Fin.last (m+1))
def rateGap (m : ℕ) (f : Fin (m+2) → S) (d : S → ℝ) (p : Fin (m+1)) :=
    d (freeState m f p) - d (finalState m f)
def reward (m : ℕ) (f : Fin (m+2) → S) (d : S → ℝ) (t : ℝ) (u : Fin (m+1) → ℝ) :=
  t*d (finalState m f) + ∑ q, rateGap m f d q * u q

def baseEndpoint (m : ℕ) (f : Fin (m+2) → S) (d : S → ℝ) (t : ℝ)
    (p : Fin (m+1)) (u : Fin m → ℝ) :=
  t*d (finalState m f) + ∑ r, rateGap m f d (p.succAbove r) * u r

def topEndpoint (m : ℕ) (f : Fin (m+2) → S) (d : S → ℝ) (t : ℝ)
    (p : Fin (m+1)) (u : Fin m → ℝ) :=
  t*d (freeState m f p) +
    ∑ r, (d (freeState m f (p.succAbove r)) - d (freeState m f p)) * u r

theorem reward_chart (m : ℕ) (f : Fin (m+2) → S) (d : S → ℝ) (t h : ℝ)
    (p : Fin (m+1)) (u : Fin m → ℝ) :
    reward m f d t (Fin.insertNth (α := fun _ => ℝ) p h u) =
      rateGap m f d p * h + baseEndpoint m f d t p u := by
  unfold reward baseEndpoint
  rw [Fin.sum_univ_succAbove _ p]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  ring

theorem topEndpoint_eq (m : ℕ) (f : Fin (m+2) → S) (d : S → ℝ) (t : ℝ)
    (p : Fin (m+1)) (u : Fin m → ℝ) :
    rateGap m f d p * (t-∑ r,u r) + baseEndpoint m f d t p u =
      topEndpoint m f d t p u := by
  simp only [rateGap,baseEndpoint,topEndpoint]
  simp_rw [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

noncomputable def baseAffine (m : ℕ) (f : Fin (m+2) → S) (d : S → ℝ) (t : ℝ)
    (p : Fin (m+1)) : (Fin m → ℝ) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ _ (t*d (finalState m f)) +
    ∑ r : Fin m, (rateGap m f d (p.succAbove r)) • AffineMap.proj r

noncomputable def topAffine (m : ℕ) (f : Fin (m+2) → S) (d : S → ℝ) (t : ℝ)
    (p : Fin (m+1)) : (Fin m → ℝ) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ _ (t*d (freeState m f p)) +
    ∑ r : Fin m, (d (freeState m f (p.succAbove r)) - d (freeState m f p)) • AffineMap.proj r

theorem baseAffine_apply (m : ℕ) (f : Fin (m+2) → S) (d : S → ℝ) (t : ℝ)
    (p : Fin (m+1)) (u : Fin m → ℝ) :
    baseAffine m f d t p u = baseEndpoint m f d t p u := by simp [baseAffine,baseEndpoint,smul_eq_mul]
theorem topAffine_apply (m : ℕ) (f : Fin (m+2) → S) (d : S → ℝ) (t : ℝ)
    (p : Fin (m+1)) (u : Fin m → ℝ) :
    topAffine m f d t p u = topEndpoint m f d t p u := by simp [topAffine,topEndpoint,smul_eq_mul]

/-- Every differing free slot gives valid endpoint witnesses for a nonspecial
path. The sole excluded word type has initial state not j and all others j. -/
theorem nonspecial_slots (m : ℕ) (f : Fin (m+2) → S) (j : S) (p : Fin (m+1))
    (h0 : f 0 ≠ j) (hs : ∃ a : Fin (m+2), a ≠ 0 ∧ f a ≠ j) :
    (finalState m f ≠ j ∨ ∃ r : Fin m, freeState m f (p.succAbove r) ≠ j) ∧
    (freeState m f p ≠ j ∨ ∃ r : Fin m, freeState m f (p.succAbove r) ≠ j) := by
  classical
  constructor
  · by_contra! h
    have hAll (q : Fin (m+1)) (hq : q ≠ p) : freeState m f q = j := by
      refine p.succAboveCases ?_ (fun r => ?_) q hq
      · intro hne; exact False.elim (hne rfl)
      · intro _; exact h.2 r
    have hp0 : p = 0 := by
      by_contra hp
      exact h0 (hAll 0 (Ne.symm hp))
    obtain ⟨a,ha,haj⟩ := hs
    revert ha haj
    refine Fin.lastCases ?_ (fun q => ?_) a
    · intro _ hf; exact hf h.1
    · intro hq hf
      have hqp : q ≠ p := by
        intro he
        subst q
        subst p
        exact hq rfl
      exact hf (hAll q hqp)
  · by_contra! h
    have hAll (q : Fin (m+1)) : freeState m f q = j := by
      exact p.succAboveCases h.1 h.2 q
    exact h0 (hAll 0)

theorem affine_endpoint_off_level (m : ℕ) (v : Fin m → ℝ) (b t z : ℝ)
    (ht : 0 < t)
    (h : b ≠ z ∨ ∃ r, v r ≠ z) :
    ∃ u : Fin m → ℝ, t*b + ∑ r, (v r-b)*u r ≠ t*z := by
  classical
  rcases h with h | ⟨r,h⟩
  · refine ⟨0,?_⟩
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    intro he
    exact h (mul_left_cancel₀ ht.ne' he)
  · refine ⟨Pi.single r t, ?_⟩
    have he : ∑ j, (v j-b) * (Pi.single r t : Fin m → ℝ) j = (v r-b)*t := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro i hi hir; simp [Pi.single_eq_of_ne hir]
      · simp
    rw [he]
    intro heq
    apply h
    exact mul_left_cancel₀ ht.ne' (by linarith [show t*b+(v r-b)*t = t*v r by ring])

theorem nonspecial_endpoint_witnesses (m : ℕ) (f : Fin (m+2) → S) (d : S → ℝ)
    (hd : Function.Injective d) (t : ℝ) (ht : 0 < t) (j : S) (p : Fin (m+1))
    (h0 : f 0 ≠ j) (hs : ∃ a : Fin (m+2), a ≠ 0 ∧ f a ≠ j) :
    (∃ u, baseAffine m f d t p u ≠ t*d j) ∧ (∃ u, topAffine m f d t p u ≠ t*d j) := by
  have h := nonspecial_slots m f j p h0 hs
  constructor
  · simp_rw [baseAffine_apply,baseEndpoint,rateGap]
    apply affine_endpoint_off_level _ _ _ _ _ ht
    rcases h.1 with h | ⟨r,h⟩
    · exact Or.inl (fun e => h (hd e))
    · exact Or.inr ⟨r,fun e => h (hd e)⟩
  · simp_rw [topAffine_apply,topEndpoint]
    apply affine_endpoint_off_level _ _ _ _ _ ht
    rcases h.2 with h | ⟨r,h⟩
    · exact Or.inl (fun e => h (hd e))
    · exact Or.inr ⟨r,fun e => h (hd e)⟩
end OracleWordSlice
#print axioms OracleWordSlice.reward_chart
#print axioms OracleWordSlice.topEndpoint_eq
#print axioms OracleWordSlice.nonspecial_slots
#print axioms OracleWordSlice.nonspecial_endpoint_witnesses

namespace OracleRealDensity
open MeasureTheory Set Filter
open scoped ENNReal Topology
variable {S : Type*}

/-- The actual real volume of the residual simplex satisfying the moving
interval condition. -/
noncomputable def sectionVolume (m : ℕ) (f : Fin (m+2) → S) (d : S → ℝ)
    (t : ℝ) (p : Fin (m+1)) (x : ℝ) : ℝ :=
  (volume.restrict (OracleCTMC.simplex m t)).real
    {u | min (OracleWordSlice.baseEndpoint m f d t p u) (OracleWordSlice.topEndpoint m f d t p u) < x ∧
          x ≤ max (OracleWordSlice.baseEndpoint m f d t p u) (OracleWordSlice.topEndpoint m f d t p u)}

noncomputable def weightedDensity (m : ℕ) (f : Fin (m+2) → S) (d : S → ℝ)
    (t C : ℝ) (p : Fin (m+1)) (x : ℝ) : ℝ :=
  C * |OracleWordSlice.rateGap m f d p|⁻¹ * sectionVolume m f d t p x

theorem sectionVolume_nonneg (m : ℕ) (f : Fin (m+2) → S) (d : S → ℝ)
    (t : ℝ) (p : Fin (m+1)) (x : ℝ) : 0 ≤ sectionVolume m f d t p x := by
  unfold sectionVolume
  simp only [measureReal_def]
  exact ENNReal.toReal_nonneg

theorem sectionVolume_bound (m : ℕ) (f : Fin (m+2) → S) (d : S → ℝ)
    (t : ℝ) (ht : 0 < t) (p : Fin (m+1)) (x : ℝ) :
    sectionVolume m f d t p x ≤ t^m/(m.factorial : ℝ) := by
  let ν := volume.restrict (OracleCTMC.simplex m t)
  have hm : ν univ ≠ ⊤ := by simpa [ν] using (OracleCTMC.simplex_finite m t).ne
  have hvol : ν.real univ = t^m/(m.factorial : ℝ) := by
    have h := OracleCTMC.simplex_integral m t ht
    rw [OracleCTMC.simplexIndicator, integral_indicator (OracleCTMC.measurable_simplex m t)] at h
    simp only [setIntegral_const, smul_eq_mul, mul_one, measureReal_def] at h
    simpa [ν,measureReal_def] using h
  rw [← hvol]
  exact measureReal_mono (subset_univ _) hm

theorem weightedDensity_nonneg (m : ℕ) (f : Fin (m+2) → S) (d : S → ℝ)
    (t C : ℝ) (hC : 0 ≤ C) (p : Fin (m+1)) (x : ℝ) :
    0 ≤ weightedDensity m f d t C p x :=
  mul_nonneg (mul_nonneg hC (inv_nonneg.mpr (abs_nonneg _))) (sectionVolume_nonneg m f d t p x)

theorem weightedDensity_bound (m : ℕ) (f : Fin (m+2) → S) (d : S → ℝ)
    (t C δ : ℝ) (ht : 0 < t) (hC : 0 ≤ C) (hδ : 0 < δ) (p : Fin (m+1))
    (hgap : δ ≤ |OracleWordSlice.rateGap m f d p|) (x : ℝ) :
    weightedDensity m f d t C p x ≤ C * δ⁻¹ * (t^m/(m.factorial : ℝ)) := by
  unfold weightedDensity
  have hi : |OracleWordSlice.rateGap m f d p|⁻¹ ≤ δ⁻¹ :=
    inv_le_inv₀ (lt_of_lt_of_le hδ hgap) hδ |>.mpr hgap
  exact mul_le_mul (mul_le_mul_of_nonneg_left hi hC) (sectionVolume_bound m f d t ht p x)
      (sectionVolume_nonneg m f d t p x) (mul_nonneg hC (inv_nonneg.mpr hδ.le))

theorem weightedDensity_measurable (m : ℕ) (f : Fin (m+2) → S) (d : S → ℝ)
    (t C : ℝ) (p : Fin (m+1)) : Measurable (weightedDensity m f d t C p) := by
  let a := OracleWordSlice.baseEndpoint m f d t p
  let b := OracleWordSlice.topEndpoint m f d t p
  have ha : Measurable a := by unfold a OracleWordSlice.baseEndpoint; fun_prop
  have hb : Measurable b := by unfold b OracleWordSlice.topEndpoint; fun_prop
  let ν := volume.restrict (OracleCTMC.simplex m t)
  have h : Measurable (fun x : ℝ => ν {u | min (a u) (b u) < x ∧ x ≤ max (a u) (b u)}) :=
    measurable_measure_prodMk_right (μ := ν)
      (OracleMovingHalf.measurable_intervalSet _ _ (ha.min hb) (ha.max hb))
  exact measurable_const.mul h.ennreal_toReal

theorem weighted_reward_density (m : ℕ) (f : Fin (m+2) → S) (d : S → ℝ)
    (t C : ℝ) (hC : 0 ≤ C) (p : Fin (m+1)) (hc : OracleWordSlice.rateGap m f d p ≠ 0) :
    ENNReal.ofReal C • Measure.map (OracleWordSlice.reward m f d t)
         (volume.restrict (OracleCTMC.simplex (m+1) t)) =
      volume.withDensity (fun x => ENNReal.ofReal (weightedDensity m f d t C p x)) := by
  have hg : Measurable (OracleWordSlice.reward m f d t) := by unfold OracleWordSlice.reward; fun_prop
  have ha : Measurable (OracleWordSlice.baseEndpoint m f d t p) := by unfold OracleWordSlice.baseEndpoint; fun_prop
  rw [OracleSimplexDensityHalf.simplex_affine_pushforward m p t _ hc _ ha _ hg
    (fun h u => OracleWordSlice.reward_chart m f d t h p u)]
  simp_rw [OracleWordSlice.topEndpoint_eq]
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext x
  unfold weightedDensity sectionVolume
  simp only [measureReal_def]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [ENNReal.ofReal_mul (mul_nonneg hC (inv_nonneg.mpr (abs_nonneg _))), ENNReal.ofReal_mul hC]
  have hfinite : (volume.restrict (OracleCTMC.simplex m t))
    {u : Fin m → ℝ | min (OracleWordSlice.baseEndpoint m f d t p u) (OracleWordSlice.topEndpoint m f d t p u) < x ∧
        x ≤ max (OracleWordSlice.baseEndpoint m f d t p u) (OracleWordSlice.topEndpoint m f d t p u)} ≠ ⊤ :=
    ne_of_lt ((measure_mono (subset_univ _)).trans_lt (by
      simpa using OracleCTMC.simplex_finite m t))
  rw [ENNReal.ofReal_toReal hfinite, mul_assoc]

end OracleRealDensity
#print axioms OracleRealDensity.weighted_reward_density

open scoped BigOperators Nat NNReal ENNReal
namespace OracleWord


theorem wordWeight_nonneg {S : Type*} (P : S → S → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (k : ℕ) (i : S) (w : Fin k → S) :
    0 ≤ wordWeight P k i w := by
  induction k generalizing i with
  | zero => simp [wordWeight]
  | succ k ih => exact mul_nonneg (hP _ _) (ih _ _)

theorem wordWeight_sum {S : Type*} [Fintype S] (P : S → S → ℝ)
    (hP : ∀ i, ∑ j, P i j = 1) (k : ℕ) (i : S) :
    ∑ w : Fin k → S, wordWeight P k i w = 1 := by
  induction k generalizing i with
  | zero => simp [wordWeight]
  | succ k ih =>
      calc
        _ = ∑ p : S × (Fin k → S), P i p.1 * wordWeight P k p.1 p.2 := by
          symm
          apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k+1) => S))
          intro p
          simp [wordWeight]
        _ = 1 := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, ih, mul_one]
          exact hP i

theorem constant_word_weight {S : Type*} (P : S → S → ℝ) (i : S) (k : ℕ) :
    wordWeight P k i (fun _ => i) = (P i i)^k := by
  induction k with
  | zero => simp [wordWeight]
  | succ k ih => rw [wordWeight, ih, pow_succ']

theorem first_jump_then_constant_weight {S : Type*} (P : S → S → ℝ) (i j : S) (k : ℕ) :
    wordWeight P (k+1) i (fun _ => j) = P i j * (P j j)^k :=
  congrArg (P i j * ·) (constant_word_weight P j k)

end OracleWord
#print axioms OracleWord.wordWeight_sum
#print axioms OracleWord.constant_word_weight
#print axioms OracleWord.first_jump_then_constant_weight

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Nat
namespace OracleLaw

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]



omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem reward_continuous (d : S → ℝ) (i : S) (k : ℕ) (w : Fin k → S) (t : ℝ) :
    Continuous (reward d i k w t) := by
  unfold reward
  fun_prop



theorem simplex_volume (k : ℕ) (t : ℝ) (ht : 0 < t) :
    volume (OracleCTMC.simplex k t) = ENNReal.ofReal (t^k/(k.factorial : ℝ)) := by
  have h := OracleCTMC.simplex_integral k t ht
  rw [OracleCTMC.simplexIndicator, integral_indicator (OracleCTMC.measurable_simplex k t)] at h
  simp only [setIntegral_const, smul_eq_mul, mul_one, measureReal_def] at h
  rw [← h, ENNReal.ofReal_toReal (OracleCTMC.simplex_finite k t).ne]

omit [Fintype S] [MeasurableSingletonClass S] in
theorem pathMeasure_univ (P : S → S → ℝ) (d : S → ℝ) (i : S) (Λ t : ℝ)
    (hΛ : 0 ≤ Λ) (ht : 0 < t) (hP : ∀ i j, 0 ≤ P i j) (k : ℕ) (w : Fin k → S) :
    pathMeasure P d i Λ t k w univ =
    ENNReal.ofReal (Real.exp (-Λ*t) * (Λ*t)^k / (k.factorial : ℝ) * OracleWord.wordWeight P k i w) := by
  unfold pathMeasure
  rw [smul_apply, smul_eq_mul, Measure.map_apply ((reward_continuous d i k w t).measurable.prodMk measurable_const) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter, simplex_volume k t ht]
  rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (OracleWord.wordWeight_nonneg P hP k i w))]
  congr 1
  rw [mul_pow]
  ring

omit [MeasurableSingletonClass S] in
theorem uniformizedLaw_univ (P : S → S → ℝ) (d : S → ℝ) (i : S) (Λ t : ℝ)
    (hΛ : 0 ≤ Λ) (ht : 0 < t) (hP : ∀ i j, 0 ≤ P i j) (hRow : ∀ i, ∑ j, P i j = 1) :
    uniformizedLaw P d i Λ t univ = 1 := by
  unfold uniformizedLaw
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [Measure.sum_apply _ MeasurableSet.univ, pathMeasure_univ P d i Λ t hΛ ht hP, tsum_fintype]
  have hFin (k : ℕ) : (∑ w : Fin k → S, ENNReal.ofReal
       (Real.exp (-Λ*t) * (Λ*t)^k / (k.factorial : ℝ) * OracleWord.wordWeight P k i w)) =
       ENNReal.ofReal (Real.exp (-Λ*t) * (Λ*t)^k / (k.factorial : ℝ)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · rw [← Finset.mul_sum, OracleWord.wordWeight_sum P hRow, mul_one]
    · intro w hw
      exact mul_nonneg (by positivity) (OracleWord.wordWeight_nonneg P hP k i w)
  simp_rw [hFin]
  let r : ℝ≥0 := ⟨Λ*t, mul_nonneg hΛ ht.le⟩
  have hs : HasSum (fun k : ℕ => Real.exp (-(Λ*t)) * (Λ*t)^k / (k.factorial : ℝ)) 1 := by
    exact ProbabilityTheory.hasSum_one_poissonMeasure r
  simp_rw [neg_mul]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable, hs.tsum_eq]
  norm_num

end OracleLaw
#print axioms OracleLaw.simplex_volume
#print axioms OracleLaw.uniformizedLaw_univ

namespace OracleLaw
variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
noncomputable def rewardAffine (d : S → ℝ) (i : S) (k : ℕ) (w : Fin k → S) (t : ℝ) :
    (Fin k → ℝ) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ _ (t*d (endState i k w)) +
    ∑ j : Fin k, (d (Fin.cons (α := fun _ => S) i w j.castSucc) - d (endState i k w)) •
      AffineMap.proj j
omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem rewardAffine_apply (d : S → ℝ) (i : S) (k : ℕ) (w : Fin k → S) (t : ℝ) (u : Fin k → ℝ) :
    rewardAffine d i k w t u = reward d i k w t u := by
  simp [rewardAffine, reward, smul_eq_mul]

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem word_constant_if_coeff_zero (d : S → ℝ) (hd : Function.Injective d)
    (i : S) (k : ℕ) (w : Fin k → S)
    (h : ∀ j : Fin k, d (Fin.cons (α := fun _ => S) i w j.castSucc) = d (endState i k w)) :
    w = fun _ => i := by
  let f : Fin (k+1) → S := Fin.cons i w
  have hall (j : Fin (k+1)) : f j = endState i k w := by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rfl
    · exact hd (h j)
  have hi : i = endState i k w := hall 0
  funext j
  exact (hall j.succ).trans hi.symm

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem reward_nonconstant_level_null (d : S → ℝ) (hd : Function.Injective d)
    (i : S) (k : ℕ) (w : Fin k → S) (t y : ℝ) (hw : w ≠ fun _ => i) :
    volume {u | reward d i k w t u = y} = 0 := by
  classical
  have hcoeff : ∃ j : Fin k,
      d (Fin.cons (α := fun _ => S) i w j.castSucc) ≠ d (endState i k w) := by
    by_contra! hh
    exact hw (word_constant_if_coeff_zero d hd i k w hh)
  obtain ⟨j,hj⟩ := hcoeff
  have h0 : reward d i k w t 0 = t*d (endState i k w) := by simp [reward]
  have h1 : reward d i k w t (Pi.single j 1) =
      t*d (endState i k w) + (d (Fin.cons (α := fun _ => S) i w j.castSucc) - d (endState i k w)) := by
    unfold reward
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro b hb hbj
      simp [Pi.single_eq_of_ne hbj]
    · simp
  let A : AffineSubspace ℝ (Fin k → ℝ) := ({y} : AffineSubspace ℝ ℝ).comap (rewardAffine d i k w t)
  have hA : A ≠ ⊤ := by
    intro heq
    have hmem (u : Fin k → ℝ) : u ∈ A := by rw [heq]; trivial
    have hy (u : Fin k → ℝ) : reward d i k w t u = y := by
      have hu := hmem u
      change rewardAffine d i k w t u ∈ ({y} : AffineSubspace ℝ ℝ) at hu
      simpa [rewardAffine_apply] using hu
    have hh0 := hy 0
    have hh1 := hy (Pi.single j 1)
    rw [h0] at hh0
    rw [h1] at hh1
    exact hj (by linarith)
  have hset : (A : Set (Fin k → ℝ)) = {u | reward d i k w t u = y} := by
    ext u
    simp [A, rewardAffine_apply]
  rw [← hset]
  exact Measure.addHaar_affineSubspace volume A hA

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem constant_full_word (i : S) (k : ℕ) :
    Fin.cons (α := fun _ => S) i (fun _ : Fin k => i) = fun _ => i := by
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem reward_constant (d : S → ℝ) (i : S) (k : ℕ) (t : ℝ) (u : Fin k → ℝ) :
    reward d i k (fun _ => i) t u = t*d i := by
  simp [reward,endState,constant_full_word]

omit [Fintype S] in
theorem pathMeasure_point_nonconstant (P : S → S → ℝ) (d : S → ℝ) (hd : Function.Injective d)
    (i : S) (Λ t : ℝ) (k : ℕ) (w : Fin k → S) (hw : w ≠ fun _ => i)
    (y : ℝ) (s : S) :
    pathMeasure P d i Λ t k w {(y,s)} = 0 := by
  unfold pathMeasure
  rw [smul_apply, smul_eq_mul, Measure.map_apply ((reward_continuous d i k w t).measurable.prodMk measurable_const) (measurableSet_singleton _)]
  have hpre : (fun u => (reward d i k w t u, endState i k w)) ⁻¹' {(y,s)} ⊆
      {u | reward d i k w t u = y} := by
    intro u hu
    exact (Prod.mk.inj (Set.mem_singleton_iff.mp hu)).1
  have hm := measure_mono_null (μ := volume) hpre (reward_nonconstant_level_null d hd i k w t y hw)
  have hr : volume.restrict (OracleCTMC.simplex k t)
      ((fun u => (reward d i k w t u, endState i k w)) ⁻¹' {(y,s)}) = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans hm.le) bot_le
  rw [hr,mul_zero]

omit [Fintype S] in
theorem pathMeasure_point_constant [DecidableEq S] (P : S → S → ℝ) (d : S → ℝ)
    (i : S) (Λ t : ℝ) (hΛ : 0 ≤ Λ) (ht : 0 < t) (hP : ∀ i j, 0 ≤ P i j)
    (k : ℕ) (y : ℝ) (s : S) :
    pathMeasure P d i Λ t k (fun _ => i) {(y,s)} =
      if (y = t*d i ∧ s = i)
      then ENNReal.ofReal (Real.exp (-Λ*t) * (Λ*t*P i i)^k / (k.factorial : ℝ))
      else 0 := by
  classical
  by_cases h : (y = t*d i ∧ s = i)
  · have hpre : (fun u => (reward d i k (fun _ => i) t u, endState i k (fun _ => i))) ⁻¹' {(y,s)} = univ := by
      ext u
      simp [reward_constant,endState,constant_full_word,h.1,h.2]
    have hmap : pathMeasure P d i Λ t k (fun _ => i) {(y,s)} =
          pathMeasure P d i Λ t k (fun _ => i) univ := by
      unfold pathMeasure
      rw [smul_apply, smul_apply, Measure.map_apply ((reward_continuous d i k (fun _ => i) t).measurable.prodMk measurable_const) (measurableSet_singleton _),
          Measure.map_apply ((reward_continuous d i k (fun _ => i) t).measurable.prodMk measurable_const) MeasurableSet.univ, hpre, preimage_univ]
    rw [ite_eq_left h, hmap, pathMeasure_univ P d i Λ t hΛ ht hP, OracleWord.constant_word_weight, mul_pow]
    congr 1
    ring
  · have hpre : (fun u => (reward d i k (fun _ => i) t u, endState i k (fun _ => i))) ⁻¹' {(y,s)} = ∅ := by
      ext u
      simp [reward_constant,endState,constant_full_word]
      intro hy hs
      exact h ⟨hy.symm,hs.symm⟩
    unfold pathMeasure
    rw [ite_eq_right h, smul_apply, Measure.map_apply ((reward_continuous d i k (fun _ => i) t).measurable.prodMk measurable_const) (measurableSet_singleton _), hpre, measure_empty, smul_zero]

end OracleLaw
#print axioms OracleLaw.reward_nonconstant_level_null
#print axioms OracleLaw.pathMeasure_point_nonconstant
#print axioms OracleLaw.pathMeasure_point_constant

namespace OracleLaw
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
theorem uniformizedLaw_point (P : S → S → ℝ) (d : S → ℝ) (hd : Function.Injective d)
    (i : S) (Λ t : ℝ) (hΛ : 0 ≤ Λ) (ht : 0 < t) (hP : ∀ i j, 0 ≤ P i j)
    (y : ℝ) (s : S) :
    uniformizedLaw P d i Λ t {(y,s)} =
      if (y = t*d i ∧ s = i)
      then ENNReal.ofReal (Real.exp (Λ*t*(P i i - 1))) else 0 := by
  classical
  unfold uniformizedLaw
  rw [Measure.sum_apply _ (measurableSet_singleton _)]
  simp_rw [Measure.sum_apply _ (measurableSet_singleton _), tsum_fintype]
  have hK (k : ℕ) :
      (∑ w : Fin k → S, pathMeasure P d i Λ t k w {(y,s)}) =
        if (y = t*d i ∧ s = i)
        then ENNReal.ofReal (Real.exp (-Λ*t) * (Λ*t*P i i)^k / (k.factorial : ℝ))
        else 0 := by
    rw [Finset.sum_eq_single (fun _ => i)]
    · exact pathMeasure_point_constant P d i Λ t hΛ ht hP k y s
    · intro w _ hne
      exact pathMeasure_point_nonconstant P d hd i Λ t k w hne y s
    · simp
  simp_rw [hK]
  by_cases h : y = t*d i ∧ s = i
  · simp_rw [ite_eq_left h]
    have hs : HasSum (fun k : ℕ => Real.exp (-Λ*t) * (Λ*t*P i i)^k / (k.factorial : ℝ))
        (Real.exp (-Λ*t) * Real.exp (Λ*t*P i i)) := by
      simpa only [mul_div_assoc, Real.exp_eq_exp_ℝ] using
        (NormedSpace.expSeries_div_hasSum_exp (Λ*t*P i i)).mul_left (Real.exp (-Λ*t))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by have hp := hP i i; positivity) hs.summable, hs.tsum_eq]
    rw [← Real.exp_add]
    congr 2
    ring
  · simp [h]


theorem endRewardLaw_atom (P : S → S → ℝ) (d : S → ℝ) (hd : Function.Injective d)
    (i j : S) (Λ t : ℝ) (hΛ : 0 ≤ Λ) (ht : 0 < t) (hP : ∀ i j, 0 ≤ P i j)
    (y : ℝ) :
    endRewardLaw P d i j Λ t {y} =
      if (y = t*d i ∧ j = i)
      then ENNReal.ofReal (Real.exp (Λ*t*(P i i - 1))) else 0 := by
  unfold endRewardLaw
  rw [Measure.map_apply measurable_fst (measurableSet_singleton _),
    Measure.restrict_apply (measurable_fst (measurableSet_singleton _))]
  have hset : (Prod.fst ⁻¹' {y} : Set (ℝ × S)) ∩ Prod.snd ⁻¹' {j} = {(y,j)} := by
    ext p; rcases p with ⟨p,q⟩; simp [Prod.mk.injEq]
  rw [hset]
  exact uniformizedLaw_point P d hd i Λ t hΛ ht hP y j
end OracleLaw
#print axioms OracleLaw.uniformizedLaw_point
#print axioms OracleLaw.endRewardLaw_atom


namespace OracleVirtualDensity
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

def fullWord (i : S) (m : ℕ) (w : Fin (m+1) → S) : Fin (m+2) → S :=
  Fin.cons (α := fun _ => S) i w

theorem gap_exists (d : S → ℝ) (hd : Function.Injective d) (i : S) (m : ℕ)
    (w : Fin (m+1) → S) (hw : w ≠ fun _ => i) :
    ∃ p : Fin (m+1), OracleWordSlice.rateGap m (fullWord i m w) d p ≠ 0 := by
  by_contra! h
  apply hw
  apply OracleLaw.word_constant_if_coeff_zero d hd i (m+1) w
  intro j
  exact sub_eq_zero.mp (h j)

noncomputable def chosenSlot (d : S → ℝ) (hd : Function.Injective d) (i : S) (m : ℕ)
    (w : Fin (m+1) → S) (hw : w ≠ fun _ => i) : Fin (m+1) :=
  Classical.choose (gap_exists d hd i m w hw)

theorem chosenSlot_nonzero (d : S → ℝ) (hd : Function.Injective d) (i : S) (m : ℕ)
    (w : Fin (m+1) → S) (hw : w ≠ fun _ => i) :
    OracleWordSlice.rateGap m (fullWord i m w) d (chosenSlot d hd i m w hw) ≠ 0 :=
  Classical.choose_spec (gap_exists d hd i m w hw)

noncomputable def pathCoeff (P : S → S → ℝ) (i : S) (Λ t : ℝ) (m : ℕ)
    (w : Fin (m+1) → S) : ℝ :=
  Real.exp (-Λ*t) * Λ^(m+1) * OracleWord.wordWeight P (m+1) i w

noncomputable def wordDensity (P : S → S → ℝ) (d : S → ℝ) (hd : Function.Injective d)
    (i : S) (Λ t : ℝ) (m : ℕ) (w : Fin (m+1) → S) : ℝ → ℝ := by
  classical
  exact if hw : w = fun _ => i then (fun _ => 0) else
    OracleRealDensity.weightedDensity m (fullWord i m w) d t (pathCoeff P i Λ t m w)
      (chosenSlot d hd i m w hw)

theorem wordDensity_nonneg (P : S → S → ℝ) (d : S → ℝ) (hd : Function.Injective d)
    (i : S) (Λ t : ℝ) (m : ℕ) (w : Fin (m+1) → S) (x : ℝ)
    (hΛ : 0 ≤ Λ) (hP : ∀ a b, 0 ≤ P a b) :
    0 ≤ wordDensity P d hd i Λ t m w x := by
  classical
  unfold wordDensity
  split
  · simp
  · apply OracleRealDensity.weightedDensity_nonneg
    unfold pathCoeff
    exact mul_nonneg (by positivity) (OracleWord.wordWeight_nonneg P hP _ _ _)

theorem wordDensity_measurable (P : S → S → ℝ) (d : S → ℝ) (hd : Function.Injective d)
    (i : S) (Λ t : ℝ) (m : ℕ) (w : Fin (m+1) → S) :
    Measurable (wordDensity P d hd i Λ t m w) := by
  classical
  unfold wordDensity
  split
  · exact measurable_const
  · exact OracleRealDensity.weightedDensity_measurable _ _ _ _ _ _

theorem exists_gap (d : S → ℝ) (hd : Function.Injective d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b : S, a ≠ b → δ ≤ |d a-d b| := by
  classical
  let T : Finset ℝ := insert 1
    ((Finset.univ.filter (fun p : S × S => p.1 ≠ p.2)).image (fun p => |d p.1-d p.2|))
  have hT : T.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨T.min' hT, ?_, ?_⟩
  · have hm := T.min'_mem hT
    rw [Finset.mem_insert] at hm
    rcases hm with h | h
    · rw [h]; norm_num
    · obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h
      rw [← he]
      exact abs_pos.mpr (sub_ne_zero.mpr (fun hh => (Finset.mem_filter.mp hp).2 (hd hh)))
  · intro a b hab
    apply Finset.min'_le T _
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab⟩,rfl⟩)

theorem wordDensity_bound (P : S → S → ℝ) (d : S → ℝ) (hd : Function.Injective d)
    (i : S) (Λ t δ : ℝ) (m : ℕ) (w : Fin (m+1) → S) (x : ℝ)
    (hΛ : 0 ≤ Λ) (ht : 0 < t) (hP : ∀ a b, 0 ≤ P a b)
    (hδ : 0 < δ) (hGap : ∀ a b, a ≠ b → δ ≤ |d a-d b|) :
    wordDensity P d hd i Λ t m w x ≤
      (Real.exp (-Λ*t) * Λ^(m+1) * δ⁻¹ * (t^m/(m.factorial : ℝ))) *
        OracleWord.wordWeight P (m+1) i w := by
  classical
  unfold wordDensity
  split
  · exact mul_nonneg (by positivity) (OracleWord.wordWeight_nonneg P hP _ _ _)
  · rename_i hw
    have hC : 0 ≤ pathCoeff P i Λ t m w := by
      unfold pathCoeff
      exact mul_nonneg (by positivity) (OracleWord.wordWeight_nonneg P hP _ _ _)
    let p := chosenSlot d hd i m w hw
    have hp := chosenSlot_nonzero d hd i m w hw
    have hh : δ ≤ |OracleWordSlice.rateGap m (fullWord i m w) d p| := by
      unfold OracleWordSlice.rateGap
      apply hGap
      intro he
      exact hp (by simp [p,OracleWordSlice.rateGap,he])
    have hb := OracleRealDensity.weightedDensity_bound m (fullWord i m w) d t
      (pathCoeff P i Λ t m w) δ ht hC hδ p hh x
    unfold pathCoeff at hb
    exact hb.trans_eq (by ring)

/-- Nonconstant virtual word has actual absolutely continuous reward law. -/
theorem word_density_measure (P : S → S → ℝ) (d : S → ℝ) (hd : Function.Injective d)
    (i : S) (Λ t : ℝ) (m : ℕ) (w : Fin (m+1) → S)
    (hΛ : 0 ≤ Λ) (hP : ∀ a b, 0 ≤ P a b)
    (hw : w ≠ fun _ => i) :
    (OracleLaw.pathMeasure P d i Λ t (m+1) w).map Prod.fst =
      volume.withDensity (fun x => ENNReal.ofReal (wordDensity P d hd i Λ t m w x)) := by
  classical
  unfold OracleLaw.pathMeasure
  rw [Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_map measurable_fst ((OracleLaw.reward_continuous d i (m+1) w t).measurable.prodMk measurable_const)]
  unfold wordDensity
  rw [dite_eq_right hw]
  have hC : 0 ≤ pathCoeff P i Λ t m w := by
    unfold pathCoeff
    exact mul_nonneg (by positivity) (OracleWord.wordWeight_nonneg P hP _ _ _)
  exact OracleRealDensity.weighted_reward_density m (fullWord i m w) d t (pathCoeff P i Λ t m w) hC
      (chosenSlot d hd i m w hw) (chosenSlot_nonzero d hd i m w hw)

end OracleVirtualDensity
#print axioms OracleVirtualDensity.word_density_measure
#print axioms OracleVirtualDensity.wordDensity_bound

open MeasureTheory Filter Set
open scoped Topology
namespace OracleDensity
/-- The signed difference of derivatives of the primitive is the one-sided a.e. density jump. -/
theorem primitive_jump (f : ℝ → ℝ) (a b l r : ℝ)
    (hf : IntervalIntegrable f volume a b) (hm : Measurable f)
    (hl : Tendsto f (𝓝[Set.Iic b] b ⊓ ae volume) (𝓝 l))
    (hr : Tendsto f (𝓝[Set.Ioi b] b ⊓ ae volume) (𝓝 r)) :
    derivWithin (fun u => ∫ x in a..u, f x) (Set.Iic b) b -
    derivWithin (fun u => ∫ x in a..u, f x) (Set.Ici b) b = l - r := by
  have hL : HasDerivWithinAt (fun u => ∫ x in a..u, f x) l (Set.Iic b) b :=
    intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right hf
      hm.stronglyMeasurable.stronglyMeasurableAtFilter hl
  have hR : HasDerivWithinAt (fun u => ∫ x in a..u, f x) r (Set.Ici b) b :=
    intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right hf
      hm.stronglyMeasurable.stronglyMeasurableAtFilter hr
  rw [hL.derivWithin (uniqueDiffWithinAt_Iic b), hR.derivWithin (uniqueDiffWithinAt_Ici b)]
/-- A one-actual-jump density, using half-open support (endpoint changes have no mass). -/
noncomputable def jumpCore (t di dj q qi qj x : ℝ) : ℝ :=
  q * Real.exp (qi * ((x-t*dj)/(di-dj)) + qj * (t - (x-t*dj)/(di-dj))) / |di-dj|

noncomputable def jumpDensity (t di dj q qi qj x : ℝ) : ℝ :=
  if min (t*di) (t*dj) < x ∧ x ≤ max (t*di) (t*dj)
  then jumpCore t di dj q qi qj x else 0

theorem jumpCore_continuous (t di dj q qi qj : ℝ) :
    Continuous (jumpCore t di dj q qi qj) := by
  unfold jumpCore
  fun_prop

theorem read_rate_from_density (t di dj q qi qj a : ℝ)
    (ht : 0 < t) (hd : di ≠ dj) (g : ℝ → ℝ)
    (hg : ContinuousAt g (t*dj))
    (hm : Measurable (fun x => jumpDensity t di dj q qi qj x + g x))
    (hf : IntervalIntegrable (fun x => jumpDensity t di dj q qi qj x + g x) volume a (t*dj)) :
    (dj-di) * Real.exp (-(t*qj)) *
    (derivWithin (fun u => ∫ x in a..u, jumpDensity t di dj q qi qj x + g x) (Iic (t*dj)) (t*dj) -
     derivWithin (fun u => ∫ x in a..u, jumpDensity t di dj q qi qj x + g x) (Ici (t*dj)) (t*dj)) = q := by
  have hc := jumpCore_continuous t di dj q qi qj
  have hv : jumpCore t di dj q qi qj (t*dj) = q * Real.exp (t*qj) / |di-dj| := by
    simp [jumpCore, mul_comm]
  rcases lt_or_gt_of_ne hd with h | h
  · have htd : t*di < t*dj := mul_lt_mul_of_pos_left h ht
    have hL : Tendsto (fun x => jumpDensity t di dj q qi qj x + g x) (𝓝[Iic (t*dj)] (t*dj)) (𝓝 (jumpCore t di dj q qi qj (t*dj) + g (t*dj))) := by
      apply ((hc.continuousAt.add hg).tendsto.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds htd), self_mem_nhdsWithin] with x hx hy
      have hy' : x ≤ t*dj := hy
      have hx' : t*di < x := hx
      simp [jumpDensity, min_eq_left htd.le, max_eq_right htd.le, hx', hy']
    have hR : Tendsto (fun x => jumpDensity t di dj q qi qj x + g x) (𝓝[Ioi (t*dj)] (t*dj)) (𝓝 (g (t*dj))) := by
      apply (hg.tendsto.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : t*dj < x := hx
      simp [jumpDensity, min_eq_left htd.le, max_eq_right htd.le, not_le.mpr hx']
    rw [primitive_jump _ _ _ _ _ hf hm (hL.mono_left inf_le_left) (hR.mono_left inf_le_left), hv]
    rw [abs_of_neg (sub_neg.mpr h)]
    have hne : -(di-dj) ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr hd)
    rw [Real.exp_neg]
    field_simp
    ring
  · have htd : t*dj < t*di := mul_lt_mul_of_pos_left h ht
    have hL : Tendsto (fun x => jumpDensity t di dj q qi qj x + g x) (𝓝[Iic (t*dj)] (t*dj)) (𝓝 (g (t*dj))) := by
      apply (hg.tendsto.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : x ≤ t*dj := hx
      simp [jumpDensity, min_eq_right htd.le, max_eq_left htd.le, not_lt.mpr hx']
    have hR : Tendsto (fun x => jumpDensity t di dj q qi qj x + g x) (𝓝[Ioi (t*dj)] (t*dj)) (𝓝 (jumpCore t di dj q qi qj (t*dj) + g (t*dj))) := by
      apply ((hc.continuousAt.add hg).tendsto.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htd), self_mem_nhdsWithin] with x hx hy
      have hy' : t*dj < x := hy
      have hx' : x < t*di := hx
      simp [jumpDensity, min_eq_right htd.le, max_eq_left htd.le, hx'.le, hy']
    rw [primitive_jump _ _ _ _ _ hf hm (hL.mono_left inf_le_left) (hR.mono_left inf_le_left), hv]
    rw [abs_of_pos (sub_pos.mpr h), Real.exp_neg]
    field_simp
    ring
/-- An affine level set with an off-level witness has Lebesgue measure zero. -/
theorem affine_level_null {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (f : E →ᵃ[ℝ] ℝ) (y : ℝ) (h : ∃ x, f x ≠ y) :
    μ {x | f x = y} = 0 := by
  let A : AffineSubspace ℝ E := ({y} : AffineSubspace ℝ ℝ).comap f
  have hA : A ≠ ⊤ := by
    intro heq
    obtain ⟨x,hx⟩ := h
    have hmem : x ∈ A := by rw [heq]; trivial
    exact hx (by simpa [A, AffineSubspace.mem_comap] using hmem)
  have hm : μ (A : Set E) = 0 := Measure.addHaar_affineSubspace μ A hA
  have hset : (A : Set E) = {x | f x = y} := by
    ext x
    simp [A]
  rw [← hset]
  exact hm
/-- Pointwise continuity of a cut-off continuous weight away from both endpoints. -/
theorem cutoff_continuousAt (a b x0 : ℝ) (w : ℝ → ℝ) (hw : ContinuousAt w x0)
    (ha : x0 ≠ a) (hb : x0 ≠ b) :
    ContinuousAt (fun x => if min a b < x ∧ x < max a b then w x else 0) x0 := by
  have hmin : x0 ≠ min a b := by
    simp only [min_def]
    split <;> assumption
  have hmax : x0 ≠ max a b := by
    simp only [max_def]
    split <;> assumption
  by_cases hin : min a b < x0 ∧ x0 < max a b
  · rw [ContinuousAt, ite_eq_left hin]
    apply hw.tendsto.congr'
    filter_upwards [eventually_gt_nhds hin.1, eventually_lt_nhds hin.2] with x hx hy
    simp [hx, hy]
  · rw [ContinuousAt, ite_eq_right hin]
    apply tendsto_const_nhds.congr'
    have hout : x0 < min a b ∨ max a b < x0 := by
      rcases lt_or_gt_of_ne hmin with h | h
      · exact Or.inl h
      · rcases lt_or_gt_of_ne hmax with h' | h'
        · exact False.elim (hin ⟨h,h'⟩)
        · exact Or.inr h'
    rcases hout with h | h
    · filter_upwards [eventually_lt_nhds h] with x hx
      simp [not_lt.mpr hx.le]
    · filter_upwards [eventually_gt_nhds h] with x hx
      simp [not_lt.mpr hx.le]

/-- The integrated moving-interval weight is continuous at a point if endpoint levels
    are null and the integrand admits an integrable dominant. -/
theorem moving_interval_continuous {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (a b : E → ℝ) (w : ℝ → E → ℝ) (x0 : ℝ) (bound : E → ℝ)
    (ha : ∀ᵐ u ∂μ, x0 ≠ a u) (hb : ∀ᵐ u ∂μ, x0 ≠ b u)
    (hw : ∀ᵐ u ∂μ, ContinuousAt (fun x => w x u) x0)
    (hM : ∀ x, AEStronglyMeasurable (fun u => if min (a u) (b u) < x ∧ x < max (a u) (b u) then w x u else 0) μ)
    (hB : ∀ x, ∀ᵐ u ∂μ, ‖(if min (a u) (b u) < x ∧ x < max (a u) (b u) then w x u else 0)‖ ≤ bound u)
    (hI : Integrable bound μ) :
    ContinuousAt (fun x => ∫ u, if min (a u) (b u) < x ∧ x < max (a u) (b u) then w x u else 0 ∂μ) x0 := by
  apply MeasureTheory.continuousAt_of_dominated (Eventually.of_forall hM) (Eventually.of_forall hB) hI
  filter_upwards [ha,hb,hw] with u hua hub huw
  exact cutoff_continuousAt (a u) (b u) x0 (fun x => w x u) huw hua hub
/-- The endpoint witness for a path with at least two actual jumps. At the
    zero remainder and the vertex assigning all time to the next state, its
    values are t times two different intensities. -/
theorem endpoint_off_level {E : Type*} (L : E → ℝ) (o e : E)
    (t da ds dj : ℝ) (ht : 0 < t) (hne : da ≠ ds)
    (h0 : L o = t*da) (h1 : L e = t*ds) :
    ∃ u, L u ≠ t*dj := by
  by_cases h : da = dj
  · refine ⟨e, ?_⟩
    rw [h1]
    intro he
    exact hne (h.trans (mul_left_cancel₀ (ne_of_gt ht) he).symm)
  · refine ⟨o, ?_⟩
    rw [h0]
    intro he
    exact h (mul_left_cancel₀ (ne_of_gt ht) he)

/-- Affine endpoint version of the higher-jump density continuity lemma.
    The endpoint hypotheses are off-level witnesses rather than a.e. continuity. -/
theorem affine_interval_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (a b : E →ᵃ[ℝ] ℝ)
    (w : ℝ → E → ℝ) (x0 : ℝ) (bound : E → ℝ)
    (ha : ∃ u, a u ≠ x0) (hb : ∃ u, b u ≠ x0)
    (hw : ∀ᵐ u ∂μ, ContinuousAt (fun x => w x u) x0)
    (hM : ∀ x, AEStronglyMeasurable (fun u => if min (a u) (b u) < x ∧ x < max (a u) (b u) then w x u else 0) μ)
    (hB : ∀ x, ∀ᵐ u ∂μ, ‖(if min (a u) (b u) < x ∧ x < max (a u) (b u) then w x u else 0)‖ ≤ bound u)
    (hI : Integrable bound μ) :
    ContinuousAt (fun x => ∫ u, if min (a u) (b u) < x ∧ x < max (a u) (b u) then w x u else 0 ∂μ) x0 := by
  apply moving_interval_continuous μ _ _ _ _ _ _ _ hw hM hB hI
  · rw [ae_iff]
    simpa [eq_comm] using affine_level_null μ a x0 ha
  · rw [ae_iff]
    simpa [eq_comm] using affine_level_null μ b x0 hb
end OracleDensity
#print axioms OracleDensity.primitive_jump
#print axioms OracleDensity.read_rate_from_density
#print axioms OracleDensity.affine_level_null

#print axioms OracleDensity.cutoff_continuousAt
#print axioms OracleDensity.moving_interval_continuous

#print axioms OracleDensity.endpoint_off_level
#print axioms OracleDensity.affine_interval_continuous

namespace OracleSliceContinuity
open MeasureTheory Set Filter
open scoped Topology ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]
/-- Finite restriction of Haar to a simplex does not spoil affine null sets.
The actual section-volume function is continuous at a target missed by the
two identically-valued affine endpoints. -/
theorem section_volume_continuous (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (R : Set E) (hR : μ R < ⊤) (a b : E →ᵃ[ℝ] ℝ)
    (ha : Measurable a) (hb : Measurable b) (x0 : ℝ)
    (hA : ∃ u, a u ≠ x0) (hB : ∃ u, b u ≠ x0) :
    ContinuousAt (fun x => (μ.restrict R).real {u |
      min (a u) (b u) < x ∧ x < max (a u) (b u)}) x0 := by
  let ν := μ.restrict R
  have hfinite : IsFiniteMeasure ν := ⟨by simpa [ν] using hR⟩
  let _ : IsFiniteMeasure ν := hfinite
  have ha0 : ∀ᵐ u ∂ν, x0 ≠ a u := by
    rw [ae_iff]
    have hm := OracleDensity.affine_level_null μ a x0 hA
    have hset : {u | ¬ x0 ≠ a u} = {u | a u = x0} := by ext u; simp [eq_comm]
    rw [hset]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans hm.le) bot_le
  have hb0 : ∀ᵐ u ∂ν, x0 ≠ b u := by
    rw [ae_iff]
    have hm := OracleDensity.affine_level_null μ b x0 hB
    have hset : {u | ¬ x0 ≠ b u} = {u | b u = x0} := by ext u; simp [eq_comm]
    rw [hset]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans hm.le) bot_le
  have hM (x : ℝ) : AEStronglyMeasurable (fun u : E =>
      if min (a u) (b u) < x ∧ x < max (a u) (b u) then (1:ℝ) else 0) ν := by
    apply Measurable.aestronglyMeasurable
    have hm : MeasurableSet {u : E | min (a u) (b u) < x ∧ x < max (a u) (b u)} :=
      (measurableSet_lt (ha.min hb) measurable_const).inter
        (measurableSet_lt measurable_const (ha.max hb))
    exact measurable_const.piecewise hm measurable_const
  have hC := OracleDensity.moving_interval_continuous ν a b
    (fun _ _ => (1:ℝ)) x0 (fun _ => 1) ha0 hb0
    (Eventually.of_forall (fun _ => continuousAt_const)) hM
    (fun _ => Eventually.of_forall (fun u => by split <;> norm_num))
    (integrable_const 1)
  have hEq (x : ℝ) :
      (∫ u, if min (a u) (b u) < x ∧ x < max (a u) (b u) then (1:ℝ) else 0 ∂ν) =
        ν.real {u | min (a u) (b u) < x ∧ x < max (a u) (b u)} := by
    let A := {u : E | min (a u) (b u) < x ∧ x < max (a u) (b u)}
    have hm : MeasurableSet A := (measurableSet_lt (ha.min hb) measurable_const).inter
      (measurableSet_lt measurable_const (ha.max hb))
    have hi : (fun u : E => if min (a u) (b u) < x ∧ x < max (a u) (b u) then (1:ℝ) else 0) =
        A.indicator (fun _ => (1:ℝ)) := by
      funext u
      simp only [A, Set.indicator, Set.mem_ofPred_eq]
    rw [hi]
    change (∫ u, A.indicator (fun _ => (1:ℝ)) u ∂ν) = ν.real A
    rw [integral_indicator hm]
    simp
  simpa only [hEq,ν] using hC
end OracleSliceContinuity
#print axioms OracleSliceContinuity.section_volume_continuous

namespace OracleSliceContinuity
open MeasureTheory Set Filter
open scoped Topology
theorem cutoff_Ioc_continuousAt (a b x0 : ℝ) (ha : x0 ≠ a) (hb : x0 ≠ b) :
    ContinuousAt (fun x => if min a b < x ∧ x ≤ max a b then (1:ℝ) else 0) x0 := by
  have hmax : x0 ≠ max a b := by
    simp only [max_def]
    split <;> assumption
  have hc := OracleDensity.cutoff_continuousAt a b x0 (fun _ => (1:ℝ)) continuousAt_const ha hb
  have heq : (fun x => if min a b < x ∧ x < max a b then (1:ℝ) else 0) =ᶠ[𝓝 x0]
      (fun x => if min a b < x ∧ x ≤ max a b then (1:ℝ) else 0) := by
    filter_upwards [eventually_ne_nhds hmax] with x hx
    simp only [lt_iff_le_and_ne]
    simp [hx]
  exact hc.congr_of_eventuallyEq heq.symm

theorem moving_Ioc_continuous {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (a b : E → ℝ) (w : ℝ → E → ℝ) (x0 : ℝ) (bound : E → ℝ)
    (ha : ∀ᵐ u ∂μ, x0 ≠ a u) (hb : ∀ᵐ u ∂μ, x0 ≠ b u)
    (hw : ∀ᵐ u ∂μ, ContinuousAt (fun x => w x u) x0)
    (hM : ∀ x, AEStronglyMeasurable (fun u => if min (a u) (b u) < x ∧ x ≤ max (a u) (b u) then w x u else 0) μ)
    (hB : ∀ x, ∀ᵐ u ∂μ, ‖(if min (a u) (b u) < x ∧ x ≤ max (a u) (b u) then w x u else 0)‖ ≤ bound u)
    (hI : Integrable bound μ) :
    ContinuousAt (fun x => ∫ u, if min (a u) (b u) < x ∧ x ≤ max (a u) (b u) then w x u else 0 ∂μ) x0 := by
  apply MeasureTheory.continuousAt_of_dominated (Eventually.of_forall hM) (Eventually.of_forall hB) hI
  filter_upwards [ha,hb,hw] with u hua hub huw
  have hc := (cutoff_Ioc_continuousAt (a u) (b u) x0 hua hub).mul huw
  convert hc using 1
  funext x
  split <;> simp_all
end OracleSliceContinuity

namespace OracleSliceContinuity
open MeasureTheory Set Filter
open scoped Topology ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]
/-- Finite restriction of Haar to a simplex does not spoil affine null sets.
The actual section-volume function is continuous at a target missed by the
two identically-valued affine endpoints. -/
theorem section_volume_Ioc_continuous (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (R : Set E) (hR : μ R < ⊤) (a b : E →ᵃ[ℝ] ℝ)
    (ha : Measurable a) (hb : Measurable b) (x0 : ℝ)
    (hA : ∃ u, a u ≠ x0) (hB : ∃ u, b u ≠ x0) :
    ContinuousAt (fun x => (μ.restrict R).real {u |
      min (a u) (b u) < x ∧ x ≤ max (a u) (b u)}) x0 := by
  let ν := μ.restrict R
  have hfinite : IsFiniteMeasure ν := ⟨by simpa [ν] using hR⟩
  let _ : IsFiniteMeasure ν := hfinite
  have ha0 : ∀ᵐ u ∂ν, x0 ≠ a u := by
    rw [ae_iff]
    have hm := OracleDensity.affine_level_null μ a x0 hA
    have hset : {u | ¬ x0 ≠ a u} = {u | a u = x0} := by ext u; simp [eq_comm]
    rw [hset]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans hm.le) bot_le
  have hb0 : ∀ᵐ u ∂ν, x0 ≠ b u := by
    rw [ae_iff]
    have hm := OracleDensity.affine_level_null μ b x0 hB
    have hset : {u | ¬ x0 ≠ b u} = {u | b u = x0} := by ext u; simp [eq_comm]
    rw [hset]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans hm.le) bot_le
  have hM (x : ℝ) : AEStronglyMeasurable (fun u : E =>
      if min (a u) (b u) < x ∧ x ≤ max (a u) (b u) then (1:ℝ) else 0) ν := by
    apply Measurable.aestronglyMeasurable
    have hm : MeasurableSet {u : E | min (a u) (b u) < x ∧ x ≤ max (a u) (b u)} :=
      (measurableSet_lt (ha.min hb) measurable_const).inter
        (measurableSet_le measurable_const (ha.max hb))
    exact measurable_const.piecewise hm measurable_const
  have hC := moving_Ioc_continuous ν a b
    (fun _ _ => (1:ℝ)) x0 (fun _ => 1) ha0 hb0
    (Eventually.of_forall (fun _ => continuousAt_const)) hM
    (fun _ => Eventually.of_forall (fun u => by split <;> norm_num))
    (integrable_const 1)
  have hEq (x : ℝ) :
      (∫ u, if min (a u) (b u) < x ∧ x ≤ max (a u) (b u) then (1:ℝ) else 0 ∂ν) =
        ν.real {u | min (a u) (b u) < x ∧ x ≤ max (a u) (b u)} := by
    let A := {u : E | min (a u) (b u) < x ∧ x ≤ max (a u) (b u)}
    have hm : MeasurableSet A := (measurableSet_lt (ha.min hb) measurable_const).inter
      (measurableSet_le measurable_const (ha.max hb))
    have hi : (fun u : E => if min (a u) (b u) < x ∧ x ≤ max (a u) (b u) then (1:ℝ) else 0) =
        A.indicator (fun _ => (1:ℝ)) := by
      funext u
      simp only [A, Set.indicator, Set.mem_ofPred_eq]
    rw [hi]
    change (∫ u, A.indicator (fun _ => (1:ℝ)) u ∂ν) = ν.real A
    rw [integral_indicator hm]
    simp
  simpa only [hEq,ν] using hC
end OracleSliceContinuity
#print axioms OracleSliceContinuity.section_volume_Ioc_continuous

namespace OracleSpecial

/-- Sum all virtual words i,j,j,... for fixed endpoint slice. -/
theorem special_word_sum (Λ t p q h c : ℝ) :
    (∑' m : ℕ, Real.exp (-Λ*t) * Λ * p / |c| *
         (Λ*q*(t-h))^m / (m.factorial : ℝ)) =
    Real.exp (-Λ*t) * Λ * p / |c| * Real.exp (Λ*q*(t-h)) := by
  have hs := (NormedSpace.expSeries_div_hasSum_exp (Λ*q*(t-h))).mul_left
      (Real.exp (-Λ*t) * Λ * p / |c|)
  rw [← Real.exp_eq_exp_ℝ] at hs
  simpa only [mul_div_assoc] using hs.tsum_eq

/-- Actual one-jump contribution differs from the first-virtual-jump word sum by
a factor exp(Λ Pii h). At the target endpoint (h=0) the difference vanishes,
so its truncated contribution is continuous there. -/
theorem cutoff_zero_continuous (x0 : ℝ) (s : Set ℝ) [DecidablePred (· ∈ s)]
    (f : ℝ → ℝ) (hf : ContinuousAt f x0) (h0 : f x0 = 0) :
    ContinuousAt (fun x => if x ∈ s then f x else 0) x0 := by
  have hzero : (if x0 ∈ s then f x0 else 0) = 0 := by simp [h0]
  rw [Metric.continuousAt_iff, hzero]
  intro ε hε
  obtain ⟨δ,hδ,hδp⟩ := (Metric.continuousAt_iff.mp hf) ε hε
  refine ⟨δ,hδ,?_⟩
  intro x hx
  by_cases h : x ∈ s
  · simpa [h,h0] using hδp hx
  · simp [h,hε]

noncomputable def specialCore (Λ t p q di dj x : ℝ) :=
  Real.exp (-Λ*t) * Λ * p / |di-dj| *
    Real.exp (Λ*q*(t-(x-t*dj)/(di-dj)))
noncomputable def actualCore (Λ t p r q di dj x : ℝ) :=
  Λ*p * Real.exp ((Λ*(r-1))*((x-t*dj)/(di-dj)) +
       Λ*(q-1)*(t-(x-t*dj)/(di-dj))) / |di-dj|

theorem special_actual_difference_continuous (Λ t p r q di dj : ℝ) :
    ContinuousAt (fun x => if min (t*di) (t*dj) < x ∧ x ≤ max (t*di) (t*dj)
      then specialCore Λ t p q di dj x - actualCore Λ t p r q di dj x
      else 0) (t*dj) := by
  let s := {x : ℝ | min (t*di) (t*dj) < x ∧ x ≤ max (t*di) (t*dj)}
  let f := fun x => specialCore Λ t p q di dj x - actualCore Λ t p r q di dj x
  have hf : ContinuousAt f (t*dj) := by
    unfold f specialCore actualCore
    fun_prop
  have h0 : f (t*dj) = 0 := by
    simp only [f, specialCore, actualCore, sub_self, zero_div, mul_zero, zero_add, sub_zero]
    have he : Real.exp (Λ*(q-1)*t) = Real.exp (-Λ*t) * Real.exp (Λ*q*t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    ring
  exact cutoff_zero_continuous (t*dj) s f hf h0
end OracleSpecial
#print axioms OracleSpecial.special_word_sum
#print axioms OracleSpecial.cutoff_zero_continuous
#print axioms OracleSpecial.special_actual_difference_continuous

namespace OracleSpecialSection
open MeasureTheory Set
open scoped ENNReal
/-- For the unique virtual-word type contributing a nonzero endpoint jump,
the density section is exactly a smaller simplex. -/
theorem special_section_eq (m : ℕ) (t c d x : ℝ) (hc : c ≠ 0) (ht : 0 < t) :
    OracleCTMC.simplex m t ∩
      {u | min d (c*(t-∑ r, u r)+d) < x ∧ x < max d (c*(t-∑ r,u r)+d)}
      = if x ∈ Ioo (min d (c*t+d)) (max d (c*t+d)) then
          OracleCTMC.simplex m (t-(x-d)/c) else ∅ := by
  classical
  let h := (x-d)/c
  have he : c*h+d = x := by unfold h; field_simp; ring
  have hglobal : h ∈ Ioo 0 t ↔ x ∈ Ioo (min d (c*t+d)) (max d (c*t+d)) := by
    rw [← he]
    exact OracleAffineSlice.affine_interval_preimage c d t h hc ht.le
  ext u
  by_cases hx : x ∈ Ioo (min d (c*t+d)) (max d (c*t+d))
  · rw [ite_eq_left hx]
    have hh := hglobal.mpr hx
    constructor
    · rintro ⟨hu,hi⟩
      have hi' : h ∈ Ioo 0 (t-∑ r,u r) := by
        apply (OracleAffineSlice.affine_interval_preimage c d (t-∑ r,u r) h hc (sub_pos.mpr hu.2).le).mpr
        rw [he]
        exact hi
      exact ⟨hu.1,by linarith [hi'.2]⟩
    · intro hu
      have hu' : u ∈ OracleCTMC.simplex m t := ⟨hu.1,by linarith [hu.2,hh.1]⟩
      refine ⟨hu',?_⟩
      have hi' : h ∈ Ioo 0 (t-∑ r,u r) := ⟨hh.1,by linarith [hu.2]⟩
      have hi := (OracleAffineSlice.affine_interval_preimage c d (t-∑ r,u r) h hc (sub_pos.mpr hu'.2).le).mp hi'
      rw [he] at hi
      exact hi
  · rw [ite_eq_right hx]
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨hu,hi⟩
    have hi' : h ∈ Ioo 0 (t-∑ r,u r) := by
      apply (OracleAffineSlice.affine_interval_preimage c d (t-∑ r,u r) h hc (sub_pos.mpr hu.2).le).mpr
      rw [he]
      exact hi
    have hsum : 0 ≤ ∑ r, u r := Finset.sum_nonneg (fun r _ => (hu.1 r).le)
    exact hx (hglobal.mp ⟨hi'.1,by linarith [hi'.2]⟩)
end OracleSpecialSection
#print axioms OracleSpecialSection.special_section_eq

namespace OracleSpecialSection
open MeasureTheory Set
open scoped ENNReal
theorem special_section_volume (m : ℕ) (t c d x : ℝ) (hc : c ≠ 0) (ht : 0 < t) :
    volume (OracleCTMC.simplex m t ∩
      {u | min d (c*(t-∑ r, u r)+d) < x ∧ x < max d (c*(t-∑ r,u r)+d)}) =
       if x ∈ Ioo (min d (c*t+d)) (max d (c*t+d)) then
           ENNReal.ofReal ((t-(x-d)/c)^m/(m.factorial : ℝ)) else 0 := by
  classical
  rw [special_section_eq m t c d x hc ht]
  by_cases hx : x ∈ Ioo (min d (c*t+d)) (max d (c*t+d))
  · rw [ite_eq_left hx, ite_eq_left hx]
    have he : c*((x-d)/c)+d = x := by field_simp; ring
    have hh : (x-d)/c ∈ Ioo (0:ℝ) t := by
      apply (OracleAffineSlice.affine_interval_preimage c d t ((x-d)/c) hc ht.le).mpr
      rwa [he]
    have hp : 0 < t-(x-d)/c := sub_pos.mpr hh.2
    have h := OracleCTMC.simplex_integral m _ hp
    rw [OracleCTMC.simplexIndicator, integral_indicator (OracleCTMC.measurable_simplex m _)] at h
    simp only [setIntegral_const, smul_eq_mul, mul_one, measureReal_def] at h
    rw [← h, ENNReal.ofReal_toReal (OracleCTMC.simplex_finite m _).ne]
  · simp [hx]
end OracleSpecialSection
#print axioms OracleSpecialSection.special_section_volume

namespace OracleSpecialSection
open MeasureTheory Set
open scoped ENNReal Nat
theorem special_section_series (Λ t p q c d x : ℝ) (hc : c ≠ 0) (ht : 0 < t) :
    (∑' m : ℕ, Real.exp (-Λ*t) * Λ^(m+1) * p * q^m / |c| *
      (volume (OracleCTMC.simplex m t ∩
       {u | min d (c*(t-∑ r, u r)+d) < x ∧ x < max d (c*(t-∑ r,u r)+d)})).toReal) =
    if x ∈ Ioo (min d (c*t+d)) (max d (c*t+d)) then
      Real.exp (-Λ*t) * Λ * p / |c| * Real.exp (Λ*q*(t-(x-d)/c))
    else 0 := by
  classical
  by_cases hx : x ∈ Ioo (min d (c*t+d)) (max d (c*t+d))
  · rw [ite_eq_left hx]
    have he : c*((x-d)/c)+d = x := by field_simp; ring
    have hh : (x-d)/c ∈ Ioo (0:ℝ) t := by
      apply (OracleAffineSlice.affine_interval_preimage c d t ((x-d)/c) hc ht.le).mpr
      rwa [he]
    have hp : 0 < t-(x-d)/c := sub_pos.mpr hh.2
    rw [← OracleSpecial.special_word_sum Λ t p q ((x-d)/c) c]
    apply tsum_congr
    intro m
    rw [special_section_volume m t c d x hc ht, ite_eq_left hx,
      ENNReal.toReal_ofReal (by positivity), pow_succ, mul_pow, mul_pow]
    ring
  · rw [ite_eq_right hx]
    simp_rw [special_section_volume _ t c d x hc ht, ite_eq_right hx, ENNReal.toReal_zero, mul_zero]
    simp
end OracleSpecialSection
#print axioms OracleSpecialSection.special_section_series

namespace OracleSpecialSection
open MeasureTheory Set
open scoped ENNReal
theorem moving_level_null (m : ℕ) (hm : 0 < m) (t c d x : ℝ) (hc : c ≠ 0) :
    volume {u : Fin m → ℝ | c*(t-∑ r,u r)+d=x} = 0 := by
  classical
  let F : (Fin m → ℝ) →ᵃ[ℝ] ℝ :=
    AffineMap.const ℝ _ (c*t+d) + ∑ r : Fin m, (-c) • AffineMap.proj r
  have hf (u : Fin m → ℝ) : F u = c*(t-∑ r,u r)+d := by
    simp [F, smul_eq_mul, ← Finset.mul_sum]
    ring
  let A : AffineSubspace ℝ (Fin m → ℝ) := ({x} : AffineSubspace ℝ ℝ).comap F
  have hA : A ≠ ⊤ := by
    intro htop
    have hval (u : Fin m → ℝ) : F u = x := by
      have hu : u ∈ A := by rw [htop]; trivial
      change F u ∈ ({x} : AffineSubspace ℝ ℝ) at hu
      simpa using hu
    let j : Fin m := ⟨0,hm⟩
    have h0 := hval 0
    have h1 := hval (Pi.single j 1)
    rw [hf] at h0 h1
    simp at h0
    have hs : ∑ r : Fin m, (Pi.single j (1:ℝ)) r = 1 := by simp
    rw [hs] at h1
    apply hc
    linarith
  have hset : (A : Set (Fin m → ℝ)) = {u | c*(t-∑ r,u r)+d=x} := by
    ext u
    simp [A, hf]
  rw [← hset]
  exact Measure.addHaar_affineSubspace volume A hA

theorem special_section_halfopen_volume (m : ℕ) (t c d x : ℝ) (hc : c ≠ 0) (ht : 0 < t) :
    volume (OracleCTMC.simplex m t ∩
      {u | min d (c*(t-∑ r, u r)+d) < x ∧ x ≤ max d (c*(t-∑ r,u r)+d)}) =
       if x ∈ Ioc (min d (c*t+d)) (max d (c*t+d)) then
           ENNReal.ofReal ((t-(x-d)/c)^m/(m.factorial : ℝ)) else 0 := by
  classical
  by_cases hm : m = 0
  · subst m
    have hsimplex : OracleCTMC.simplex 0 t = univ := by ext u; simp [OracleCTMC.simplex,ht]
    simp only [hsimplex, univ_inter, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ENNReal.ofReal_one]
    by_cases hx : x ∈ Ioc (min d (c*t+d)) (max d (c*t+d))
    · have hset : {u : Fin 0 → ℝ | min d (c*t+d) < x ∧ x ≤ max d (c*t+d)} = univ := by
        ext u; simp [hx.1,hx.2]
      rw [hset, ite_eq_left hx, volume_pi]
      simp
    · have hset : {u : Fin 0 → ℝ | min d (c*t+d) < x ∧ x ≤ max d (c*t+d)} = ∅ := by
        ext u
        change (min d (c*t+d) < x ∧ x ≤ max d (c*t+d)) ↔ False
        exact ⟨hx, False.elim⟩
      rw [hset, ite_eq_right hx, measure_empty]
  · have hm0 : 0 < m := Nat.pos_of_ne_zero hm
    rcases lt_or_gt_of_ne hc with hcneg | hcpos
    · have hglob : c*t+d < d := by linarith [mul_neg_of_neg_of_pos hcneg ht]
      by_cases hx : x=d
      · subst x
        have hset : OracleCTMC.simplex m t ∩
            {u | min d (c*(t-∑ r,u r)+d) < d ∧ d ≤ max d (c*(t-∑ r,u r)+d)} =
            OracleCTMC.simplex m t := by
          ext u
          constructor
          · exact fun h => h.1
          · intro hu
            have hl : c*(t-∑ r,u r)+d < d := by
              linarith [mul_neg_of_neg_of_pos hcneg (sub_pos.mpr hu.2)]
            exact ⟨hu, (min_le_right _ _).trans_lt hl, le_max_left _ _⟩
        rw [hset, min_eq_right hglob.le, max_eq_left hglob.le,
            ite_eq_left (show d ∈ Ioc (c*t+d) d from ⟨hglob,le_rfl⟩)]
        simp only [sub_self, zero_div, sub_zero]
        have h := OracleCTMC.simplex_integral m t ht
        rw [OracleCTMC.simplexIndicator, integral_indicator (OracleCTMC.measurable_simplex m t)] at h
        simp only [setIntegral_const, smul_eq_mul, mul_one, measureReal_def] at h
        rw [← h, ENNReal.ofReal_toReal (OracleCTMC.simplex_finite m t).ne]
      · have hset : OracleCTMC.simplex m t ∩
            {u | min d (c*(t-∑ r,u r)+d) < x ∧ x ≤ max d (c*(t-∑ r,u r)+d)} =
          OracleCTMC.simplex m t ∩
            {u | min d (c*(t-∑ r,u r)+d) < x ∧ x < max d (c*(t-∑ r,u r)+d)} := by
          ext u
          constructor
          · rintro ⟨hu,hi⟩
            have hl : c*(t-∑ r,u r)+d < d := by
              linarith [mul_neg_of_neg_of_pos hcneg (sub_pos.mpr hu.2)]
            exact ⟨hu,hi.1,(lt_of_le_of_ne (by simpa [max_eq_left hl.le] using hi.2) hx).trans_le (le_max_left _ _)⟩
          · exact fun ⟨hu,hi⟩ => ⟨hu,hi.1,hi.2.le⟩
        rw [hset, special_section_volume m t c d x hc ht, min_eq_right hglob.le, max_eq_left hglob.le]
        by_cases hi : x ∈ Ioo (c*t+d) d
        · rw [ite_eq_left hi, ite_eq_left (show x ∈ Ioc (c*t+d) d from ⟨hi.1,hi.2.le⟩)]
        · have hnot : x ∉ Ioc (c*t+d) d := fun h => hi ⟨h.1,lt_of_le_of_ne h.2 hx⟩
          rw [ite_eq_right hi,ite_eq_right hnot]
    · have hglob : d < c*t+d := by linarith [mul_pos hcpos ht]
      let H := OracleCTMC.simplex m t ∩
          {u | min d (c*(t-∑ r,u r)+d) < x ∧ x ≤ max d (c*(t-∑ r,u r)+d)}
      let O := OracleCTMC.simplex m t ∩
          {u | min d (c*(t-∑ r,u r)+d) < x ∧ x < max d (c*(t-∑ r,u r)+d)}
      let B := {u : Fin m → ℝ | c*(t-∑ r,u r)+d=x}
      have hle : volume O ≤ volume H := by
        apply measure_mono
        intro u hu
        exact ⟨hu.1,hu.2.1,hu.2.2.le⟩
      have hsub : H ⊆ O ∪ B := by
        rintro u ⟨hu,hi⟩
        have hl : d < c*(t-∑ r,u r)+d := by
          linarith [mul_pos hcpos (sub_pos.mpr hu.2)]
        by_cases he : x < max d (c*(t-∑ r,u r)+d)
        · exact Or.inl ⟨hu,hi.1,he⟩
        · exact Or.inr (by change c*(t-∑ r,u r)+d=x; have h := le_antisymm hi.2 (le_of_not_gt he); simpa [max_eq_right hl.le] using h.symm)
      have hzero : volume B = 0 := moving_level_null m hm0 t c d x hc
      have hvol : volume H = volume O := le_antisymm
        ((measure_mono hsub).trans (by
          simpa [hzero] using (measure_union_le O B (μ := volume)))) hle
      change volume H = _
      rw [hvol]
      unfold O
      rw [special_section_volume m t c d x hc ht, min_eq_left hglob.le, max_eq_right hglob.le]
      by_cases hx : x = c*t+d
      · subst x
        rw [ite_eq_right (show c*t+d ∉ Ioo d (c*t+d) by simp),
            ite_eq_left (show c*t+d ∈ Ioc d (c*t+d) from ⟨hglob,le_rfl⟩)]
        have he : (c*t+d-d)/c = t := by field_simp; ring
        rw [he, sub_self, zero_pow hm, zero_div, ENNReal.ofReal_zero]
      · by_cases hi : x ∈ Ioo d (c*t+d)
        · rw [ite_eq_left hi, ite_eq_left (show x ∈ Ioc d (c*t+d) from ⟨hi.1,hi.2.le⟩)]
        · have hnot : x ∉ Ioc d (c*t+d) := fun h => hi ⟨h.1,lt_of_le_of_ne h.2 hx⟩
          rw [ite_eq_right hi,ite_eq_right hnot]
end OracleSpecialSection
#print axioms OracleSpecialSection.special_section_halfopen_volume

namespace OracleSpecialSection
open MeasureTheory Set
open scoped ENNReal Nat
theorem special_section_halfopen_series (Λ t p q c d x : ℝ) (hc : c ≠ 0) (ht : 0 < t) :
    (∑' m : ℕ, Real.exp (-Λ*t) * Λ^(m+1) * p * q^m / |c| *
      (volume (OracleCTMC.simplex m t ∩
       {u | min d (c*(t-∑ r, u r)+d) < x ∧ x ≤ max d (c*(t-∑ r,u r)+d)})).toReal) =
    if x ∈ Ioc (min d (c*t+d)) (max d (c*t+d)) then
      Real.exp (-Λ*t) * Λ * p / |c| * Real.exp (Λ*q*(t-(x-d)/c))
    else 0 := by
  classical
  by_cases hx : x ∈ Ioc (min d (c*t+d)) (max d (c*t+d))
  · rw [ite_eq_left hx]
    have hh : (x-d)/c ≤ t := by
      rcases lt_or_gt_of_ne hc with hn | hp
      · have hglob : c*t+d < d := by linarith [mul_neg_of_neg_of_pos hn ht]
        apply (div_le_iff_of_neg hn).mpr
        have hl := hx.1
        rw [min_eq_right hglob.le] at hl
        linarith
      · have hglob : d < c*t+d := by linarith [mul_pos hp ht]
        apply (div_le_iff₀ hp).mpr
        have hl := hx.2
        rw [max_eq_right hglob.le] at hl
        linarith
    have hp : 0 ≤ t-(x-d)/c := sub_nonneg.mpr hh
    rw [← OracleSpecial.special_word_sum Λ t p q ((x-d)/c) c]
    apply tsum_congr
    intro m
    rw [special_section_halfopen_volume m t c d x hc ht, ite_eq_left hx,
      ENNReal.toReal_ofReal (by positivity), pow_succ, mul_pow, mul_pow]
    ring
  · rw [ite_eq_right hx]
    simp_rw [special_section_halfopen_volume _ t c d x hc ht, ite_eq_right hx, ENNReal.toReal_zero, mul_zero]
    simp
end OracleSpecialSection
#print axioms OracleSpecialSection.special_section_halfopen_series

namespace OracleVirtualDensity
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
set_option linter.unusedSectionVars false

theorem weightedDensity_nonspecial_continuous (m : ℕ) (f : Fin (m+2) → S) (d : S → ℝ)
    (hd : Function.Injective d) (t C : ℝ) (ht : 0 < t) (j : S) (p : Fin (m+1))
    (h0 : f 0 ≠ j) (hs : ∃ a : Fin (m+2), a ≠ 0 ∧ f a ≠ j) :
    ContinuousAt (OracleRealDensity.weightedDensity m f d t C p) (t*d j) := by
  have hw := OracleWordSlice.nonspecial_endpoint_witnesses m f d hd t ht j p h0 hs
  have ha : Measurable (OracleWordSlice.baseAffine m f d t p) := by
    change Measurable (fun u => OracleWordSlice.baseAffine m f d t p u)
    simp_rw [OracleWordSlice.baseAffine_apply]
    unfold OracleWordSlice.baseEndpoint
    fun_prop
  have hb : Measurable (OracleWordSlice.topAffine m f d t p) := by
    change Measurable (fun u => OracleWordSlice.topAffine m f d t p u)
    simp_rw [OracleWordSlice.topAffine_apply]
    unfold OracleWordSlice.topEndpoint
    fun_prop
  have h := OracleSliceContinuity.section_volume_Ioc_continuous volume (OracleCTMC.simplex m t)
    (OracleCTMC.simplex_finite m t) _ _ ha hb (t*d j) hw.1 hw.2
  have hV : ContinuousAt (OracleRealDensity.sectionVolume m f d t p) (t*d j) := by
    change ContinuousAt (fun x => (volume.restrict (OracleCTMC.simplex m t)).real
      {u | min (OracleWordSlice.baseEndpoint m f d t p u) (OracleWordSlice.topEndpoint m f d t p u) < x ∧
        x ≤ max (OracleWordSlice.baseEndpoint m f d t p u) (OracleWordSlice.topEndpoint m f d t p u)}) (t*d j)
    simpa only [OracleWordSlice.baseAffine_apply,OracleWordSlice.topAffine_apply] using h
  exact continuousAt_const.mul hV

theorem wordDensity_nonspecial_continuous (P : S → S → ℝ) (d : S → ℝ) (hd : Function.Injective d)
    (i j : S) (hij : i ≠ j) (Λ t : ℝ) (ht : 0 < t)
    (m : ℕ) (w : Fin (m+1) → S) (hnot : w ≠ fun _ => j) :
    ContinuousAt (wordDensity P d hd i Λ t m w) (t*d j) := by
  classical
  unfold wordDensity
  split
  · exact continuousAt_const
  · apply weightedDensity_nonspecial_continuous _ _ _ hd _ _ ht j _ hij
    by_contra! hh
    apply hnot
    funext r
    exact hh r.succ (Fin.succ_ne_zero r)

theorem special_word_nonconstant (i j : S) (hij : i ≠ j) (m : ℕ) :
    (fun _ : Fin (m+1) => j) ≠ (fun _ => i) := by
  intro hh
  exact hij (congrFun hh 0).symm

theorem special_final_state (i j : S) (m : ℕ) :
    OracleWordSlice.finalState m (fullWord i m (fun _ => j)) = j := by
  unfold OracleWordSlice.finalState fullWord
  rw [← Fin.succ_last]
  rfl

theorem special_other_state (i j : S) (m : ℕ) (p : Fin (m+1)) (hp : p ≠ 0) :
    OracleWordSlice.freeState m (fullWord i m (fun _ => j)) p = j := by
  revert hp
  refine Fin.cases ?_ (fun r => ?_) p
  · intro h; exact False.elim (h rfl)
  · intro _
    rfl

theorem chosenSlot_special_zero (d : S → ℝ) (hd : Function.Injective d)
    (i j : S) (hij : i ≠ j) (m : ℕ) :
    chosenSlot d hd i m (fun _ => j) (special_word_nonconstant i j hij m) = 0 := by
  by_contra h
  have hn := chosenSlot_nonzero d hd i m (fun _ => j) (special_word_nonconstant i j hij m)
  apply hn
  unfold OracleWordSlice.rateGap
  rw [special_other_state i j m _ h, special_final_state]
  ring

theorem special_rateGap (i j : S) (d : S → ℝ) (m : ℕ) :
    OracleWordSlice.rateGap m (fullWord i m (fun _ => j)) d 0 = d i-d j := by
  unfold OracleWordSlice.rateGap
  rw [special_final_state]
  rfl

theorem special_baseEndpoint (i j : S) (d : S → ℝ) (m : ℕ) (t : ℝ) (u : Fin m → ℝ) :
    OracleWordSlice.baseEndpoint m (fullWord i m (fun _=>j)) d t 0 u = t*d j := by
  unfold OracleWordSlice.baseEndpoint
  rw [special_final_state]
  have hz (r : Fin m) : OracleWordSlice.rateGap m (fullWord i m (fun _=>j)) d
      ((0 : Fin (m+1)).succAbove r) = 0 := by
    unfold OracleWordSlice.rateGap
    rw [special_other_state i j m _ (Fin.succAbove_ne _ _),special_final_state]
    ring
  have hz' (r : Fin m) : OracleWordSlice.rateGap m (fullWord i m (fun _=>j)) d r.succ = 0 := by
    simpa using hz r
  simp [hz']

theorem special_topEndpoint (i j : S) (d : S → ℝ) (m : ℕ) (t : ℝ) (u : Fin m → ℝ) :
    OracleWordSlice.topEndpoint m (fullWord i m (fun _=>j)) d t 0 u =
      (d i-d j)*(t-∑ r,u r)+t*d j := by
  rw [← OracleWordSlice.topEndpoint_eq,special_rateGap,special_baseEndpoint]

theorem special_word_density_shape (P : S → S → ℝ) (d : S → ℝ) (hd : Function.Injective d)
    (i j : S) (hij : i ≠ j) (Λ t x : ℝ) (m : ℕ) :
    wordDensity P d hd i Λ t m (fun _ => j) x =
      Real.exp (-Λ*t) * Λ^(m+1) * P i j * (P j j)^m / |d i-d j| *
      (volume (OracleCTMC.simplex m t ∩
       {u | min (t*d j) ((d i-d j)*(t-∑ r,u r)+t*d j) < x ∧
           x ≤ max (t*d j) ((d i-d j)*(t-∑ r,u r)+t*d j)})).toReal := by
  classical
  unfold wordDensity
  rw [dite_eq_right (special_word_nonconstant i j hij m),chosenSlot_special_zero d hd i j hij m]
  unfold OracleRealDensity.weightedDensity OracleRealDensity.sectionVolume pathCoeff
  simp_rw [special_rateGap,special_baseEndpoint,special_topEndpoint,OracleWord.first_jump_then_constant_weight]
  rw [measureReal_def,Measure.restrict_apply]
  · rw [inter_comm]; ring
  · have ha : Measurable (fun u : Fin m → ℝ => min (t*d j) ((d i-d j)*(t-∑ r,u r)+t*d j)) := by fun_prop
    have hb : Measurable (fun u : Fin m → ℝ => max (t*d j) ((d i-d j)*(t-∑ r,u r)+t*d j)) := by fun_prop
    exact (measurableSet_lt ha measurable_const).inter (measurableSet_le measurable_const hb)

end OracleVirtualDensity
#print axioms OracleVirtualDensity.wordDensity_nonspecial_continuous
#print axioms OracleVirtualDensity.special_word_density_shape

namespace OracleVirtualDensity
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Nat
variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
set_option linter.unusedSectionVars false

theorem wordDensity_sum_bound (P : S → S → ℝ) (d : S → ℝ) (hd : Function.Injective d)
    (i : S) (Λ t δ : ℝ) (m : ℕ) (x : ℝ)
    (hΛ : 0 ≤ Λ) (ht : 0 < t) (hP : ∀ a b, 0 ≤ P a b)
    (hRow : ∀ a, ∑ b, P a b = 1) (hδ : 0 < δ)
    (hGap : ∀ a b, a ≠ b → δ ≤ |d a-d b|) :
    (∑ w : Fin (m+1) → S, wordDensity P d hd i Λ t m w x) ≤
       Real.exp (-Λ*t) * Λ^(m+1) * δ⁻¹ * (t^m/(m.factorial : ℝ)) := by
  classical
  calc
    _ ≤ ∑ w : Fin (m+1) → S, (Real.exp (-Λ*t) * Λ^(m+1) * δ⁻¹ * (t^m/(m.factorial : ℝ))) *
        OracleWord.wordWeight P (m+1) i w :=
      Finset.sum_le_sum (fun w _ => wordDensity_bound P d hd i Λ t δ m w x hΛ ht hP hδ hGap)
    _ = _ := by rw [← Finset.mul_sum,OracleWord.wordWeight_sum P hRow,mul_one]

theorem wordDensity_majorant_summable (Λ t δ : ℝ) :
    Summable (fun m : ℕ => Real.exp (-Λ*t) * Λ^(m+1) * δ⁻¹ * (t^m/(m.factorial : ℝ))) := by
  have hs := (Real.summable_pow_div_factorial (Λ*t)).mul_left (Real.exp (-Λ*t)*Λ*δ⁻¹)
  apply hs.congr
  intro m
  rw [mul_pow,pow_succ]
  ring

theorem special_word_sum_exact (P : S → S → ℝ) (d : S → ℝ) (hd : Function.Injective d)
    (i j : S) (hij : i ≠ j) (Λ t x : ℝ) (ht : 0 < t) :
    (∑' m : ℕ, wordDensity P d hd i Λ t m (fun _=>j) x) =
      if min (t*d i) (t*d j) < x ∧ x ≤ max (t*d i) (t*d j)
      then OracleSpecial.specialCore Λ t (P i j) (P j j) (d i) (d j) x
      else 0 := by
  classical
  simp_rw [special_word_density_shape P d hd i j hij Λ t x]
  have hc : d i-d j ≠ 0 := sub_ne_zero.mpr (fun h=>hij (hd h))
  rw [OracleSpecialSection.special_section_halfopen_series _ _ _ _ _ _ _ hc ht]
  have he : (d i-d j)*t+t*d j = t*d i := by ring
  rw [he,min_comm (t*d j),max_comm (t*d j)]
  rfl

/-- Exact continuous correction between sum of all special virtual words and
the actual one-jump exponential density used by the inverse theorem. -/
theorem special_word_correction_continuous (P : S → S → ℝ) (d : S → ℝ) (hd : Function.Injective d)
    (i j : S) (hij : i ≠ j) (Λ t : ℝ) (ht : 0 < t) :
    ContinuousAt (fun x =>
      (∑' m : ℕ, wordDensity P d hd i Λ t m (fun _=>j) x) -
        OracleDensity.jumpDensity t (d i) (d j) (Λ*P i j)
          (Λ*(P i i-1)) (Λ*(P j j-1)) x) (t*d j) := by
  have h := OracleSpecial.special_actual_difference_continuous Λ t (P i j) (P i i) (P j j) (d i) (d j)
  have he : (fun x =>
      (∑' m : ℕ, wordDensity P d hd i Λ t m (fun _=>j) x) -
        OracleDensity.jumpDensity t (d i) (d j) (Λ*P i j)
          (Λ*(P i i-1)) (Λ*(P j j-1)) x) =
      (fun x => if min (t*d i) (t*d j) < x ∧ x ≤ max (t*d i) (t*d j)
      then OracleSpecial.specialCore Λ t (P i j) (P j j) (d i) (d j) x -
           OracleSpecial.actualCore Λ t (P i j) (P i i) (P j j) (d i) (d j) x
      else 0) := by
    funext x
    rw [special_word_sum_exact P d hd i j hij Λ t x ht]
    unfold OracleDensity.jumpDensity
    split <;> simp [OracleDensity.jumpCore,OracleSpecial.actualCore]
  rw [he]
  exact h
end OracleVirtualDensity
#print axioms OracleVirtualDensity.wordDensity_sum_bound
#print axioms OracleVirtualDensity.wordDensity_majorant_summable
#print axioms OracleVirtualDensity.special_word_sum_exact
#print axioms OracleVirtualDensity.special_word_correction_continuous



open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace OracleDensityCompare
noncomputable section

def rowWithDensity (a mass : ℝ) (f : ℝ → ℝ) : Measure ℝ :=
  ENNReal.ofReal mass • Measure.dirac a + volume.withDensity (fun x => ENNReal.ofReal (f x))

/-- The density component has no atoms, even for a merely measurable
nonnegative integrable density. -/
theorem density_atom_zero (f : ℝ → ℝ) (a : ℝ) :
    volume.withDensity (fun x => ENNReal.ofReal (f x)) {a} = 0 :=
  withDensity_absolutelyContinuous _ _ (by simp)

/-- The actual no-jump atom reads off the diagonal. -/
theorem row_atom (a mass : ℝ) (f : ℝ → ℝ) :
    rowWithDensity a mass f {a} = ENNReal.ofReal mass := by
  rw [rowWithDensity, add_apply, smul_apply, smul_eq_mul, density_atom_zero]
  simp

theorem row_diag_eq (a t q q' : ℝ) (ht : 0 < t) (f g : ℝ → ℝ)
    (heq : rowWithDensity a (Real.exp (t*q)) f =
      rowWithDensity a (Real.exp (t*q')) g) : q = q' := by
  have hh := congrArg (fun μ : Measure ℝ => μ {a}) heq
  simp only [row_atom] at hh
  have hreal := congrArg ENNReal.toReal hh
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
  exact mul_left_cancel₀ (ne_of_gt ht) (Real.exp_injective hreal)

/-- Equality of a row measure with identical designated atom implies actual
a.e. equality of its nonnegative density. The atom masses need not be
assumed equal: the equality is derived from the literal singletons. -/
theorem row_density_ae_eq (a m m' : ℝ) (f g : ℝ → ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hnf : ∀ x, 0 ≤ f x) (hng : ∀ x, 0 ≤ g x)
    (heq : rowWithDensity a m f = rowWithDensity a m' g) :
    f =ᵐ[volume] g := by
  have hm := congrArg (fun μ : Measure ℝ => μ {a}) heq
  simp only [row_atom] at hm
  have hwd : volume.withDensity (fun x => ENNReal.ofReal (f x)) =
      volume.withDensity (fun x => ENNReal.ofReal (g x)) := by
    ext s hs
    have hh := congrArg (fun μ : Measure ℝ => μ s) heq
    simp only [rowWithDensity, add_apply, smul_apply, smul_eq_mul, ← hm] at hh
    have hmt : ENNReal.ofReal m * Measure.dirac a s ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (Measure.dirac a) s)
    exact (ENNReal.add_left_inj hmt).mp (by simpa only [add_comm] using hh)
  have hae := (withDensity_eq_iff_of_sigmaFinite hf.ennreal_ofReal.aemeasurable
     hg.ennreal_ofReal.aemeasurable).mp hwd
  filter_upwards [hae] with x hx
  have hreal := congrArg ENNReal.toReal hx
  simpa [ENNReal.toReal_ofReal (hnf x), ENNReal.toReal_ofReal (hng x)] using hreal

/-- Actual Lebesgue primitives agree at every upper endpoint when
their density representatives agree a.e. -/
theorem primitive_eq_of_ae (f g : ℝ → ℝ) (a : ℝ) (h : f =ᵐ[volume] g) :
    (fun u => ∫ x in a..u, f x) = (fun u => ∫ x in a..u, g x) := by
  funext u
  exact intervalIntegral.integral_congr_ae (h.mono fun _ hx _ => hx)

/-- Two row laws with the physically established density decompositions
at a destination signature have equal transition rates when the
destination diagonal has already been read from its own no-jump atom.
The arbitrary continuous remainders may differ. -/
theorem directed_rate_eq_of_rows (t di dj qi qi' qj q q' base : ℝ)
    (ht : 0 < t) (hd : di ≠ dj) (g g' : ℝ → ℝ)
    (hc : ContinuousAt g (t*dj)) (hc' : ContinuousAt g' (t*dj))
    (hM : Measurable (fun x => OracleDensity.jumpDensity t di dj q qi qj x + g x))
    (hM' : Measurable (fun x => OracleDensity.jumpDensity t di dj q' qi' qj x + g' x))
    (hN : ∀ x, 0 ≤ OracleDensity.jumpDensity t di dj q qi qj x + g x)
    (hN' : ∀ x, 0 ≤ OracleDensity.jumpDensity t di dj q' qi' qj x + g' x)
    (hI : IntervalIntegrable (fun x => OracleDensity.jumpDensity t di dj q qi qj x + g x)
      volume base (t*dj))
    (hI' : IntervalIntegrable (fun x => OracleDensity.jumpDensity t di dj q' qi' qj x + g' x)
      volume base (t*dj))
    (heq : rowWithDensity (t*di) (Real.exp (t*qi))
      (fun x => OracleDensity.jumpDensity t di dj q qi qj x + g x) =
      rowWithDensity (t*di) (Real.exp (t*qi'))
      (fun x => OracleDensity.jumpDensity t di dj q' qi' qj x + g' x)) :
    q = q' := by
  have hae := row_density_ae_eq _ _ _ _ _ hM hM' hN hN' heq
  have hp := primitive_eq_of_ae _ _ base hae
  have hq := OracleDensity.read_rate_from_density t di dj q qi qj base ht hd g hc hM hI
  have hq' := OracleDensity.read_rate_from_density t di dj q' qi' qj base ht hd g' hc' hM' hI'
  rw [hp] at hq
  exact hq.symm.trans hq'

/-- Physical density decomposition obligations of a one-bin CTMC
law. This contains no uniqueness or rate-inverse hypothesis. For each
source state it names its density and its own no-jump atom; at any other
state's endpoint it separates the literal one-jump density term from
a continuous remainder. -/
structure RowDensityData {I : Type*} (t : ℝ) (d : I → ℝ)
    (Q : I → I → ℝ) (G : I → Measure ℝ) where
  f : I → ℝ → ℝ
  measurable : ∀ i, Measurable (f i)
  nonneg : ∀ i x, 0 ≤ f i x
  integrable : ∀ i, Integrable (f i) volume
  row_eq : ∀ i, G i = rowWithDensity (t*d i) (Real.exp (t*Q i i)) (f i)
  remainder : ∀ i j, i ≠ j → ∃ g : ℝ → ℝ, ContinuousAt g (t*d j) ∧
    f i = fun x => OracleDensity.jumpDensity t (d i) (d j) (Q i j) (Q i i) (Q j j) x + g x

/-- All generator entries, including zeros and diagonal entries, are
identified from equal conditional row laws under a common calibration
relabeling, once the literal physical density decompositions are proved. -/
theorem generator_eq_of_equal_rows {I J : Type*}
    (e : I ≃ J) (t : ℝ) (ht : 0 < t)
    (d : I → ℝ) (d' : J → ℝ) (hd : Function.Injective d)
    (hcal : ∀ i, d i = d' (e i))
    (Q : I → I → ℝ) (Q' : J → J → ℝ)
    (G : I → Measure ℝ) (G' : J → Measure ℝ)
    (R : RowDensityData t d Q G) (R' : RowDensityData t d' Q' G')
    (heq : ∀ i, G i = G' (e i)) :
    ∀ i j, Q i j = Q' (e i) (e j) := by
  have hdiag (i : I) : Q i i = Q' (e i) (e i) := by
    have hh := heq i
    rw [R.row_eq, R'.row_eq, ← hcal i] at hh
    exact row_diag_eq _ t _ _ ht _ _ hh
  intro i j
  by_cases hij : i = j
  · subst j
    exact hdiag i
  have hdij : d i ≠ d j := fun h => hij (hd h)
  obtain ⟨g,hc,hf⟩ := R.remainder i j hij
  obtain ⟨g',hc',hf'⟩ := R'.remainder (e i) (e j) (fun h => hij (e.injective h))
  rw [← hcal j] at hc'
  rw [← hcal i, ← hcal j, ← hdiag j] at hf'
  have hm := R.measurable i
  have hm' := R'.measurable (e i)
  have hn := R.nonneg i
  have hn' := R'.nonneg (e i)
  have hi := (R.integrable i).intervalIntegrable (a := 0) (b := t*d j)
  have hi' := (R'.integrable (e i)).intervalIntegrable (a := 0) (b := t*d j)
  rw [hf] at hm hn hi
  rw [hf'] at hm' hn' hi'
  have hh := heq i
  rw [R.row_eq, R'.row_eq, ← hcal i, hf, hf'] at hh
  exact directed_rate_eq_of_rows t (d i) (d j) (Q i i) (Q' (e i) (e i))
    (Q j j) (Q i j) (Q' (e i) (e j)) 0 ht hdij g g' hc hc'
    hm hm' hn hn' hi hi' hh

theorem row_atoms_exact (a m : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    rowWithDensity a m f {y} = if y = a then ENNReal.ofReal m else 0 := by
  by_cases h : y = a
  · subst y
    simp [row_atom]
  · rw [rowWithDensity, add_apply, smul_apply, smul_eq_mul, density_atom_zero]
    simp [h, Measure.dirac_apply' _ (measurableSet_singleton _)]

theorem RowDensityData.atom_iff {I : Type*} {t : ℝ} {d : I → ℝ}
    {Q : I → I → ℝ} {G : I → Measure ℝ} (R : RowDensityData t d Q G) :
    ∀ i y, G i {y} ≠ 0 ↔ t*d i = y := by
  intro i y
  rw [R.row_eq, row_atoms_exact]
  by_cases h : y = t*d i
  · simp [h, ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)]
  · simp [h, ne_comm.mp h]

#print axioms RowDensityData.atom_iff

#print axioms generator_eq_of_equal_rows

#print axioms directed_rate_eq_of_rows
#print axioms row_diag_eq
#print axioms row_density_ae_eq
#print axioms primitive_eq_of_ae
end
end OracleDensityCompare



open MeasureTheory Set
open scoped ENNReal

namespace OracleInverse
noncomputable section
open OracleAssembly OracleDensityCompare OracleBox

/-- Exact count-to-directed-generator inverse for the downstream bin,
including unknown calibration alignment, conditional on the explicitly
stated physical one-bin atom and density decomposition lemmas. -/
theorem downstream_generator_eq {I J : Type*} [Fintype I] [Fintype J]
    (M t : ℝ) (ht : 0 < t)
    (F G : I → Measure ℝ) (F' G' : J → Measure ℝ)
    [∀ i, SFinite (G i)] [∀ j, SFinite (G' j)]
    [IsFiniteMeasure (twoBinLaw F G)] [IsFiniteMeasure (twoBinLaw F' G')]
    (a : I → ℝ) (c : J → ℝ)
    (d : I → ℝ) (d' : J → ℝ)
    (ha : Function.Injective a) (hc : Function.Injective c)
    (hd : Function.Injective d) (_hd' : Function.Injective d')
    (Q : I → I → ℝ) (Q' : J → J → ℝ)
    (R : RowDensityData t d Q G) (R' : RowDensityData t d' Q' G')
    (hF : ∀ i x, F i {x} ≠ 0 ↔ a i = x)
    (hF' : ∀ j x, F' j {x} ≠ 0 ↔ c j = x)
    (hp : ∀ i, G i univ = 1) (hp' : ∀ j, G' j univ = 1)
    (hSupport : ∀ᵐ x ∂twoBinLaw F G, x ∈ (Set.Icc (0 : ℝ) M) ×ˢ (Set.Icc (0 : ℝ) M))
    (hSupport' : ∀ᵐ x ∂twoBinLaw F' G', x ∈ (Set.Icc (0 : ℝ) M) ×ˢ (Set.Icc (0 : ℝ) M))
    (hcount : ∀ k : Fin 2 →₀ ℕ, realCountMass (twoBinLaw F G) k =
      realCountMass (twoBinLaw F' G') k) :
    ∃ e : I ≃ J, (∀ i, a i = c (e i) ∧ d i = d' (e i)) ∧
      ∀ i j, Q i j = Q' (e i) (e j) := by
  have hμ := real_joint_eq_of_counts M _ _ hSupport hSupport' hcount
  obtain ⟨e,he⟩ := forward_rows_eq_of_twoBinLaw F G F' G' hμ a
    (fun i => t*d i) c (fun j => t*d' j) ha hc hF hF' R.atom_iff R'.atom_iff hp hp'
  have hcal : ∀ i, d i = d' (e i) := fun i =>
    mul_left_cancel₀ (ne_of_gt ht) (he i).2.1
  exact ⟨e,fun i => ⟨(he i).1,hcal i⟩,
    generator_eq_of_equal_rows e t ht d d' hd hcal Q Q' G G' R R' (fun i => (he i).2.2)⟩

/-- In the homogeneous model, once the physical no-jump mass identities
are proved, the same count law recovers both the generator and the
arbitrary full-support initial state law. -/
theorem homogeneous_generator_and_start_eq {I J : Type*} [Fintype I] [Fintype J]
    (M t1 t2 : ℝ) (ht1 : 0 < t1) (ht2 : 0 < t2)
    (F G : I → Measure ℝ) (F' G' : J → Measure ℝ)
    [∀ i, SFinite (G i)] [∀ j, SFinite (G' j)]
    [IsFiniteMeasure (twoBinLaw F G)] [IsFiniteMeasure (twoBinLaw F' G')]
    (d : I → ℝ) (d' : J → ℝ) (hd : Function.Injective d) (hd' : Function.Injective d')
    (Q : I → I → ℝ) (Q' : J → J → ℝ)
    (R : RowDensityData t2 d Q G) (R' : RowDensityData t2 d' Q' G')
    (α : I → ℝ) (α' : J → ℝ)
    (hα : ∀ i, 0 < α i) (hα' : ∀ j, 0 < α' j)
    (hF : ∀ i x, F i {x} ≠ 0 ↔ t1*d i = x)
    (hF' : ∀ j x, F' j {x} ≠ 0 ↔ t1*d' j = x)
    (hAtom : ∀ i, F i {t1*d i} = ENNReal.ofReal (α i * Real.exp (t1*Q i i)))
    (hAtom' : ∀ j, F' j {t1*d' j} = ENNReal.ofReal (α' j * Real.exp (t1*Q' j j)))
    (hp : ∀ i, G i univ = 1) (hp' : ∀ j, G' j univ = 1)
    (hSupport : ∀ᵐ x ∂twoBinLaw F G, x ∈ (Set.Icc (0 : ℝ) M) ×ˢ (Set.Icc (0 : ℝ) M))
    (hSupport' : ∀ᵐ x ∂twoBinLaw F' G', x ∈ (Set.Icc (0 : ℝ) M) ×ˢ (Set.Icc (0 : ℝ) M))
    (hcount : ∀ k : Fin 2 →₀ ℕ, realCountMass (twoBinLaw F G) k =
      realCountMass (twoBinLaw F' G') k) :
    ∃ e : I ≃ J, (∀ i, d i = d' (e i) ∧ α i = α' (e i)) ∧
      ∀ i j, Q i j = Q' (e i) (e j) := by
  have ha := integrated_label_injective t1 ht1 d hd
  have hc := integrated_label_injective t1 ht1 d' hd'
  obtain ⟨e,he,hQ⟩ := downstream_generator_eq M t2 ht2 F G F' G'
    (fun i => t1*d i) (fun j => t1*d' j) d d' ha hc hd hd' Q Q' R R'
    hF hF' hp hp' hSupport hSupport' hcount
  refine ⟨e,fun i => ⟨(he i).2,?_⟩,hQ⟩
  have hμ := real_joint_eq_of_counts M _ _ hSupport hSupport' hcount
  have hm : F i {t1*d i} = F' (e i) {t1*d' (e i)} := by
    rw [← verticalRaw_actual_mass F G _ ha hF hp i,
      ← verticalRaw_actual_mass F' G' _ hc hF' hp' (e i), hμ, (he i).1]
  rw [hAtom,hAtom'] at hm
  have hh := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_ofReal (mul_pos (hα _) (Real.exp_pos _)).le,
      ENNReal.toReal_ofReal (mul_pos (hα' _) (Real.exp_pos _)).le] at hh
  exact start_from_atom t1 _ _ _ _ (hQ i i) hh

/-- Stationary-switch inverse conditional on the physically checked
stationary reversed-row representation, plus one-bin density profiles
for both the downstream and reversed upstream generators. -/
theorem switch_generators_eq {I J : Type*} [Fintype I] [Fintype J]
    (M t1 t2 : ℝ) (ht1 : 0 < t1) (ht2 : 0 < t2)
    (F G H : I → Measure ℝ) (F' G' H' : J → Measure ℝ)
    [∀ i, SFinite (G i)] [∀ j, SFinite (G' j)]
    [IsFiniteMeasure (twoBinLaw F G)] [IsFiniteMeasure (twoBinLaw F' G')]
    (d1 d2 : I → ℝ) (d1' d2' : J → ℝ)
    (hd1 : Function.Injective d1) (hd1' : Function.Injective d1')
    (hd2 : Function.Injective d2) (hd2' : Function.Injective d2')
    (π : I → ℝ) (π' : J → ℝ)
    (hπ : ∀ i, 0 < π i) (hπ' : ∀ j, 0 < π' j)
    (Q1 Q2 : I → I → ℝ) (Q1' Q2' : J → J → ℝ)
    (R2 : RowDensityData t2 d2 Q2 G) (R2' : RowDensityData t2 d2' Q2' G')
    (R1 : RowDensityData t1 d1 (reverseRate π Q1) H)
    (R1' : RowDensityData t1 d1' (reverseRate π' Q1') H')
    (hF : ∀ i x, F i {x} ≠ 0 ↔ t1*d1 i = x)
    (hF' : ∀ j x, F' j {x} ≠ 0 ↔ t1*d1' j = x)
    (hp : ∀ i, G i univ = 1) (hp' : ∀ j, G' j univ = 1)
    (hr : ∀ i, H i univ = 1) (hr' : ∀ j, H' j univ = 1)
    (hrev : ∀ i, F i = ENNReal.ofReal (π i) • H i)
    (hrev' : ∀ j, F' j = ENNReal.ofReal (π' j) • H' j)
    (hSupport : ∀ᵐ x ∂twoBinLaw F G, x ∈ (Set.Icc (0 : ℝ) M) ×ˢ (Set.Icc (0 : ℝ) M))
    (hSupport' : ∀ᵐ x ∂twoBinLaw F' G', x ∈ (Set.Icc (0 : ℝ) M) ×ˢ (Set.Icc (0 : ℝ) M))
    (hcount : ∀ k : Fin 2 →₀ ℕ, realCountMass (twoBinLaw F G) k =
      realCountMass (twoBinLaw F' G') k) :
    ∃ e : I ≃ J, (∀ i, d1 i = d1' (e i) ∧ d2 i = d2' (e i) ∧ π i = π' (e i)) ∧
      (∀ i j, Q1 i j = Q1' (e i) (e j)) ∧ ∀ i j, Q2 i j = Q2' (e i) (e j) := by
  have hμ := real_joint_eq_of_counts M _ _ hSupport hSupport' hcount
  let a : I → ℝ := fun i => t1*d1 i
  let c : J → ℝ := fun j => t1*d1' j
  let b : I → ℝ := fun i => t2*d2 i
  let d : J → ℝ := fun j => t2*d2' j
  have ha : Function.Injective a := integrated_label_injective t1 ht1 d1 hd1
  have hc : Function.Injective c := integrated_label_injective t1 ht1 d1' hd1'
  have hb : Function.Injective b := integrated_label_injective t2 ht2 d2 hd2
  have hd : Function.Injective d := integrated_label_injective t2 ht2 d2' hd2'
  have hM (i : I) : F i univ = ENNReal.ofReal (π i) := by
    rw [hrev, smul_apply, smul_eq_mul, hr, mul_one]
  have hM' (j : J) : F' j univ = ENNReal.ofReal (π' j) := by
    rw [hrev', smul_apply, smul_eq_mul, hr', mul_one]
  have hRevReal (i : I) : F i = F i univ • H i := by
    rw [hM, ← hrev]
  have hRevReal' (j : J) : F' j = F' j univ • H' j := by
    rw [hM', ← hrev']
  obtain ⟨e,he⟩ := actual_rows_eq _ _ hμ a b c d ha hc
    (first_marginal_atoms F G a hp hF) (first_marginal_atoms F' G' c hp' hF')
    G H G' H' (verticalRaw_actual_row F G a ha hF hp)
    (verticalRaw_actual_row F' G' c hc hF' hp') R2.atom_iff R2'.atom_iff
    (horizontalRaw_actual_row F G H b hb R2.atom_iff hr hRevReal)
    (horizontalRaw_actual_row F' G' H' d hd R2'.atom_iff hr' hRevReal')
  have hcal1 (i : I) : d1 i = d1' (e i) :=
    mul_left_cancel₀ (ne_of_gt ht1) (he i).1
  have hcal2 (i : I) : d2 i = d2' (e i) :=
    mul_left_cancel₀ (ne_of_gt ht2) (he i).2.1
  have hQ2 := generator_eq_of_equal_rows e t2 ht2 d2 d2' hd2 hcal2 Q2 Q2'
    G G' R2 R2' (fun i => (he i).2.2.1)
  have hQrev := generator_eq_of_equal_rows e t1 ht1 d1 d1' hd1 hcal1
    (reverseRate π Q1) (reverseRate π' Q1') H H' R1 R1' (fun i => (he i).2.2.2)
  have hMass (i : I) : (twoBinLaw F G).map Prod.snd {b i} =
      G i {b i} * ENNReal.ofReal (π i) := by
    rw [← horizontalRaw_mass, horizontalRaw_at_label F G b hb R2.atom_iff,
      smul_apply, smul_eq_mul, hM]
  have hMass' (j : J) : (twoBinLaw F' G').map Prod.snd {d j} =
      G' j {d j} * ENNReal.ofReal (π' j) := by
    rw [← horizontalRaw_mass, horizontalRaw_at_label F' G' d hd R2'.atom_iff,
      smul_apply, smul_eq_mul, hM']
  have hstart (i : I) : π i = π' (e i) := by
    have hh : G i {b i} * ENNReal.ofReal (π i) =
        G' (e i) {d (e i)} * ENNReal.ofReal (π' (e i)) := by
      rw [← hMass, ← hMass', hμ, (he i).2.1]
    have hf : G i {b i} = ENNReal.ofReal (Real.exp (t2*Q2 i i)) := by
      rw [R2.row_eq]
      exact row_atom _ _ _
    have hf' : G' (e i) {d (e i)} = ENNReal.ofReal (Real.exp (t2*Q2' (e i) (e i))) := by
      rw [R2'.row_eq]
      exact row_atom _ _ _
    rw [hf,hf', ← hQ2 i i] at hh
    have hreal := congrArg ENNReal.toReal hh
    simp only [ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (hπ i).le,
      ENNReal.toReal_ofReal (hπ' (e i)).le] at hreal
    exact mul_left_cancel₀ (Real.exp_ne_zero _) hreal
  exact ⟨e,fun i => ⟨hcal1 i,hcal2 i,hstart i⟩,
    originalRates_eq_of_reversed e π π' hπ hstart Q1 Q1' hQrev,hQ2⟩

#print axioms switch_generators_eq

#print axioms downstream_generator_eq
#print axioms homogeneous_generator_and_start_eq
end
end OracleInverse



open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace OraclePhysical
noncomputable section
open OracleAssembly OracleInverse OracleBox OracleDensityCompare

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]




omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Every finite real row generator admits the literal uniformization
representation used by the actual path model. No restriction to a
special generator family is imposed by the P,Λ formulation. -/
theorem canonical_uniformization_valid (Q : S → S → ℝ)
    (hOff : ∀ i j, i ≠ j → 0 ≤ Q i j)
    (hRow : ∀ i, ∑ j, Q i j = 0) :
    0 < uniformizationRate Q ∧ (∀ i j, 0 ≤ uniformizationTransition Q i j) ∧
      (∀ i, ∑ j, uniformizationTransition Q i j = 1) ∧
      generator (uniformizationTransition Q) (uniformizationRate Q) = Q := by
  let Λ : ℝ := uniformizationRate Q
  have hΛ : 0 < Λ := by
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => abs_nonneg _)
  let P : S → S → ℝ := uniformizationTransition Q
  change 0 < Λ ∧ (∀ i j, 0 ≤ P i j) ∧
      (∀ i, ∑ j, P i j = 1) ∧ generator P Λ = Q
  refine ⟨hΛ,?_,?_,?_⟩
  · intro i j
    by_cases h : i = j
    · subst j
      have hle : |Q i i| ≤ ∑ j, |Q j j| :=
        Finset.single_le_sum (f := fun j : S => |Q j j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      have hq : -Λ ≤ Q i i := by
        have := neg_abs_le (Q i i)
        unfold Λ uniformizationRate
        linarith
      change 0 ≤ (if i = i then 1 else 0) + Q i i / Λ
      have hdiv : -1 ≤ Q i i / Λ := (le_div_iff₀ hΛ).mpr (by linarith)
      rw [ite_eq_left rfl]
      linarith
    · change 0 ≤ (if i = j then 1 else 0) + Q i j / Λ
      simp [h, div_nonneg (hOff i j h) hΛ.le]
  · intro i
    change (∑ j, ((if i = j then (1 : ℝ) else 0) + Q i j / Λ)) = 1
    rw [Finset.sum_add_distrib, ← Finset.sum_div, hRow, zero_div, add_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [ne_comm.mp hj]
    · simp
  · funext i j
    unfold generator P uniformizationTransition
    change Λ * ((if i = j then 1 else 0) + Q i j / Λ - if i = j then 1 else 0) = Q i j
    rw [add_sub_cancel_left, mul_comm, div_mul_cancel₀ _ (ne_of_gt hΛ)]

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem uniformization_exists (Q : S → S → ℝ)
    (hOff : ∀ i j, i ≠ j → 0 ≤ Q i j)
    (hRow : ∀ i, ∑ j, Q i j = 0) :
    ∃ (Λ : ℝ) (P : S → S → ℝ), 0 < Λ ∧ (∀ i j, 0 ≤ P i j) ∧
      (∀ i, ∑ j, P i j = 1) ∧ generator P Λ = Q :=
  ⟨uniformizationRate Q, uniformizationTransition Q, canonical_uniformization_valid Q hOff hRow⟩

#print axioms canonical_uniformization_valid
#print axioms uniformization_exists



omit [DecidableEq S] [MeasurableSingletonClass S] in
theorem rewardLaw_univ (P : S → S → ℝ) (d : S → ℝ) (i : S) (Λ t : ℝ)
    (hΛ : 0 ≤ Λ) (ht : 0 < t) (hP : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, ∑ j, P i j = 1) :
    rewardLaw P d i Λ t univ = 1 := by
  rw [rewardLaw, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  exact OracleLaw.uniformizedLaw_univ P d i Λ t hΛ ht hP hr

theorem endRewardLaw_atoms (P : S → S → ℝ) (d : S → ℝ) (hd : Function.Injective d)
    (Λ t : ℝ) (hΛ : 0 ≤ Λ) (ht : 0 < t) (hP : ∀ i j, 0 ≤ P i j) :
    ∀ i j x, OracleLaw.endRewardLaw P d i j Λ t {x} ≠ 0 ↔
      i = j ∧ t*d i = x := by
  intro i j x
  rw [OracleLaw.endRewardLaw_atom P d hd i j Λ t hΛ ht hP]
  by_cases h : x = t*d i ∧ j = i
  · rw [ite_eq_left h]
    constructor
    · intro _
      exact ⟨h.2.symm,h.1.symm⟩
    · intro _
      exact ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
  · rw [ite_eq_right h]
    constructor
    · intro hzero
      exact False.elim (hzero rfl)
    · rintro ⟨hi,hx⟩
      exact False.elim (h ⟨hx.symm,hi.symm⟩)

theorem firstEnd_atoms (P : S → S → ℝ) (d : S → ℝ) (hd : Function.Injective d)
    (α : S → ℝ) (hα : ∀ i, 0 < α i) (Λ t : ℝ) (hΛ : 0 ≤ Λ)
    (ht : 0 < t) (hP : ∀ i j, 0 ≤ P i j) :
    ∀ j x, firstEnd P d α Λ t j {x} ≠ 0 ↔ t*d j = x := by
  exact weightedEnd_atoms _ _ (fun i => t*d i)
    (fun i => ENNReal.ofReal_ne_zero_iff.mpr (hα i))
    (endRewardLaw_atoms P d hd Λ t hΛ ht hP)

theorem firstEnd_atom_mass (P : S → S → ℝ) (d : S → ℝ) (hd : Function.Injective d)
    (α : S → ℝ) (hα : ∀ i, 0 < α i) (Λ t : ℝ) (hΛ : 0 ≤ Λ)
    (ht : 0 < t) (hP : ∀ i j, 0 ≤ P i j) (i : S) :
    firstEnd P d α Λ t i {t*d i} =
      ENNReal.ofReal (α i * Real.exp (t*generator P Λ i i)) := by
  rw [firstEnd, weightedEnd_atom_mass _ _ (fun i => t*d i)
      (endRewardLaw_atoms P d hd Λ t hΛ ht hP)]
  rw [OracleLaw.endRewardLaw_atom P d hd i i Λ t hΛ ht hP]
  simp only [ite_true, and_self]
  rw [← ENNReal.ofReal_mul (hα i).le]
  congr 2
  simp [generator]
  ring

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem reward_bounds (d : S → ℝ) (B : ℝ) (hd0 : ∀ i, 0 ≤ d i) (hdB : ∀ i, d i ≤ B)
    (i : S) (k : ℕ) (w : Fin k → S) (t : ℝ) (u : Fin k → ℝ)
    (hu : u ∈ OracleCTMC.simplex k t) :
    OracleLaw.reward d i k w t u ∈ Icc (0 : ℝ) (t*B) := by
  have hsum : ∑ j, u j ≤ t := hu.2.le
  have hu0 : ∀ j, 0 ≤ u j := fun j => (hu.1 j).le
  have hr : OracleLaw.reward d i k w t u =
      (t-∑ j,u j) * d (OracleLaw.endState i k w) +
      ∑ j : Fin k, d (Fin.cons (α := fun _ => S) i w j.castSucc) * u j := by
    unfold OracleLaw.reward
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [hr]
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hsum) (hd0 _))
      (Finset.sum_nonneg fun j _ => mul_nonneg (hd0 _) (hu0 j))
  · calc
      _ ≤ (t-∑ j,u j)*B + ∑ j : Fin k, B*u j :=
        add_le_add (mul_le_mul_of_nonneg_left (hdB _) (sub_nonneg.mpr hsum))
          (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hdB _) (hu0 j))
      _ = t*B := by rw [← Finset.mul_sum]; ring

omit [Fintype S] [DecidableEq S] [MeasurableSingletonClass S] in
/-- Every virtual path component is supported in the physical reward
interval. -/
theorem path_reward_support (P : S → S → ℝ) (d : S → ℝ) (B : ℝ)
    (hd0 : ∀ i, 0 ≤ d i) (hdB : ∀ i, d i ≤ B)
    (i : S) (Λ t : ℝ) (k : ℕ) (w : Fin k → S) :
    OracleLaw.pathMeasure P d i Λ t k w (Prod.fst ⁻¹' (Icc (0 : ℝ) (t*B))ᶜ) = 0 := by
  have hmap : Measurable (fun u : Fin k → ℝ =>
      (OracleLaw.reward d i k w t u, OracleLaw.endState i k w)) :=
    (OracleLaw.reward_continuous d i k w t).measurable.prodMk measurable_const
  unfold OracleLaw.pathMeasure
  rw [smul_apply, smul_eq_mul, Measure.map_apply hmap
    (measurable_fst measurableSet_Icc.compl)]
  rw [Measure.restrict_apply (hmap (measurable_fst measurableSet_Icc.compl))]
  have he : (fun u => (OracleLaw.reward d i k w t u, OracleLaw.endState i k w)) ⁻¹'
      (Prod.fst ⁻¹' (Icc (0 : ℝ) (t*B))ᶜ) ∩ OracleCTMC.simplex k t = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro u hu
    exact hu.1 (reward_bounds d B hd0 hdB i k w t u hu.2)
  rw [he, measure_empty, mul_zero]

omit [Fintype S] [DecidableEq S] [MeasurableSingletonClass S] in
theorem uniformized_reward_support (P : S → S → ℝ) (d : S → ℝ) (B : ℝ)
    (hd0 : ∀ i, 0 ≤ d i) (hdB : ∀ i, d i ≤ B) (i : S) (Λ t : ℝ) :
    OracleLaw.uniformizedLaw P d i Λ t (Prod.fst ⁻¹' (Icc (0 : ℝ) (t*B))ᶜ) = 0 := by
  unfold OracleLaw.uniformizedLaw
  rw [Measure.sum_apply _ (measurable_fst measurableSet_Icc.compl)]
  apply tsum_eq_zero_iff.mpr
  intro k
  rw [Measure.sum_apply _ (measurable_fst measurableSet_Icc.compl)]
  exact tsum_eq_zero_iff.mpr fun w => path_reward_support P d B hd0 hdB i Λ t k w

omit [Fintype S] [DecidableEq S] [MeasurableSingletonClass S] in
theorem rewardLaw_support (P : S → S → ℝ) (d : S → ℝ) (B : ℝ)
    (hd0 : ∀ i, 0 ≤ d i) (hdB : ∀ i, d i ≤ B) (i : S) (Λ t : ℝ) :
    rewardLaw P d i Λ t (Icc (0 : ℝ) (t*B))ᶜ = 0 := by
  rw [rewardLaw, Measure.map_apply measurable_fst measurableSet_Icc.compl]
  exact uniformized_reward_support P d B hd0 hdB i Λ t

omit [Fintype S] [DecidableEq S] [MeasurableSingletonClass S] in
theorem endRewardLaw_support (P : S → S → ℝ) (d : S → ℝ) (B : ℝ)
    (hd0 : ∀ i, 0 ≤ d i) (hdB : ∀ i, d i ≤ B) (i j : S) (Λ t : ℝ) :
    OracleLaw.endRewardLaw P d i j Λ t (Icc (0 : ℝ) (t*B))ᶜ = 0 := by
  rw [OracleLaw.endRewardLaw, Measure.map_apply measurable_fst measurableSet_Icc.compl]
  rw [Measure.restrict_apply (measurable_fst measurableSet_Icc.compl)]
  exact measure_mono_null (μ := OracleLaw.uniformizedLaw P d i Λ t)
    Set.inter_subset_left (uniformized_reward_support P d B hd0 hdB i Λ t)

omit [Fintype S] [DecidableEq S] [MeasurableSingletonClass S] in
/-- Each initial-state weighted first end submeasure is supported in
the actual reward interval. -/
theorem firstEnd_support (P : S → S → ℝ) (d : S → ℝ) (B : ℝ)
    (hd0 : ∀ i, 0 ≤ d i) (hdB : ∀ i, d i ≤ B) (α : S → ℝ) (j : S) (Λ t : ℝ) :
    firstEnd P d α Λ t j (Icc (0 : ℝ) (t*B))ᶜ = 0 := by
  unfold firstEnd weightedEnd
  rw [Measure.sum_apply _ measurableSet_Icc.compl]
  simp [smul_apply, smul_eq_mul, endRewardLaw_support P d B hd0 hdB]

/-- A submeasure supported in the physical reward interval is also
supported in a larger common interval. -/
theorem support_of_larger (μ : Measure ℝ) {a b : ℝ} (hab : a ≤ b)
    (h : μ (Icc (0 : ℝ) a)ᶜ = 0) : μ (Icc (0 : ℝ) b)ᶜ = 0 :=
  measure_mono_null (Set.compl_subset_compl.mpr (Icc_subset_Icc_right hab)) h

theorem twoBinLaw_support_box {I : Type*} (F G : I → Measure ℝ)
    [∀ i, SFinite (G i)] (M : ℝ)
    (hF : ∀ i, F i (Icc (0 : ℝ) M)ᶜ = 0)
    (hG : ∀ i, G i (Icc (0 : ℝ) M)ᶜ = 0) :
    ∀ᵐ x ∂twoBinLaw F G, x ∈ (Icc (0 : ℝ) M) ×ˢ (Icc (0 : ℝ) M) := by
  rw [ae_iff]
  change twoBinLaw F G ((Icc (0 : ℝ) M) ×ˢ (Icc (0 : ℝ) M))ᶜ = 0
  unfold twoBinLaw
  rw [Measure.sum_apply _ (measurableSet_Icc.prod measurableSet_Icc).compl]
  apply tsum_eq_zero_iff.mpr
  intro i
  have hsub : ((Icc (0 : ℝ) M) ×ˢ (Icc (0 : ℝ) M))ᶜ ⊆
      ((Icc (0 : ℝ) M)ᶜ ×ˢ (univ : Set ℝ)) ∪ ((univ : Set ℝ) ×ˢ (Icc (0 : ℝ) M)ᶜ) := by
    intro x hx
    simp only [mem_compl_iff, mem_prod, mem_union, mem_univ, and_true, true_and] at *
    tauto
  apply measure_mono_null hsub
  apply measure_union_null
  · rw [Measure.prod_prod, hF, zero_mul]
  · rw [Measure.prod_prod, hG, mul_zero]

omit [DecidableEq S] [MeasurableSingletonClass S] in
theorem endRewardLaw_finite (P : S → S → ℝ) (d : S → ℝ) (i j : S) (Λ t : ℝ)
    (hΛ : 0 ≤ Λ) (ht : 0 < t) (hP : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, ∑ j, P i j = 1) :
    IsFiniteMeasure (OracleLaw.endRewardLaw P d i j Λ t) := by
  constructor
  rw [OracleLaw.endRewardLaw, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  calc
    _ ≤ OracleLaw.uniformizedLaw P d i Λ t univ := Measure.restrict_apply_le _ _
    _ = 1 := OracleLaw.uniformizedLaw_univ P d i Λ t hΛ ht hP hr
    _ < ∞ := ENNReal.one_lt_top

omit [DecidableEq S] [MeasurableSingletonClass S] in
theorem firstEnd_finite (P : S → S → ℝ) (d : S → ℝ) (α : S → ℝ) (j : S)
    (Λ t : ℝ) (hΛ : 0 ≤ Λ) (ht : 0 < t) (hP : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, ∑ j, P i j = 1) :
    IsFiniteMeasure (firstEnd P d α Λ t j) := by
  constructor
  unfold firstEnd weightedEnd
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  apply ENNReal.sum_lt_top.mpr
  intro i _
  have : IsFiniteMeasure (OracleLaw.endRewardLaw P d i j Λ t) :=
    endRewardLaw_finite P d i j Λ t hΛ ht hP hr
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

omit [DecidableEq S] [MeasurableSingletonClass S] in
theorem rewardLaw_finite (P : S → S → ℝ) (d : S → ℝ) (i : S) (Λ t : ℝ)
    (hΛ : 0 ≤ Λ) (ht : 0 < t) (hP : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, ∑ j, P i j = 1) : IsFiniteMeasure (rewardLaw P d i Λ t) := by
  constructor
  rw [rewardLaw_univ P d i Λ t hΛ ht hP hr]
  exact ENNReal.one_lt_top

theorem twoBinLaw_finite {I : Type*} [Fintype I] (F G : I → Measure ℝ)
    [∀ i, IsFiniteMeasure (F i)] [∀ i, IsFiniteMeasure (G i)] :
    IsFiniteMeasure (twoBinLaw F G) := by
  constructor
  unfold twoBinLaw
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun i _ => measure_lt_top _ _

omit [DecidableEq S] in
/-- The actual first-bin boundary-state end submeasures partition the
normalized one-bin path law. -/
theorem endRewardLaw_total (P : S → S → ℝ) (d : S → ℝ) (i : S) (Λ t : ℝ)
    (hΛ : 0 ≤ Λ) (ht : 0 < t) (hP : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, ∑ j, P i j = 1) :
    ∑ j, OracleLaw.endRewardLaw P d i j Λ t univ = 1 := by
  have he (j : S) : OracleLaw.endRewardLaw P d i j Λ t univ =
      (OracleLaw.uniformizedLaw P d i Λ t).map Prod.snd {j} := by
    rw [OracleLaw.endRewardLaw, Measure.map_apply measurable_fst MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Measure.map_apply measurable_snd (measurableSet_singleton _)]
  simp_rw [he]
  rw [sum_measure_singleton]
  simp only [Finset.coe_univ, Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ]
  exact OracleLaw.uniformizedLaw_univ P d i Λ t hΛ ht hP hr

omit [DecidableEq S] in
/-- For an actual full initial probability law, the boundary product
construct is itself a probability measure. -/
theorem physical_twoBinLaw_univ (P P2 : S → S → ℝ) (d d2 : S → ℝ)
    (α : S → ℝ) (hα : ∀ i, 0 ≤ α i) (hαsum : ∑ i, α i = 1)
    (Λ Λ2 t1 t2 : ℝ) (hΛ : 0 ≤ Λ) (hΛ2 : 0 ≤ Λ2)
    (ht1 : 0 < t1) (ht2 : 0 < t2)
    (hP : ∀ i j, 0 ≤ P i j) (hP2 : ∀ i j, 0 ≤ P2 i j)
    (hr : ∀ i, ∑ j, P i j = 1) (hr2 : ∀ i, ∑ j, P2 i j = 1) :
    twoBinLaw (firstEnd P d α Λ t1) (fun i => rewardLaw P2 d2 i Λ2 t2) univ = 1 := by
  have : ∀ i, IsFiniteMeasure (rewardLaw P2 d2 i Λ2 t2) :=
    fun i => rewardLaw_finite P2 d2 i Λ2 t2 hΛ2 ht2 hP2 hr2
  unfold twoBinLaw
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp_rw [← Set.univ_prod_univ, Measure.prod_prod,
    rewardLaw_univ P2 d2 _ Λ2 t2 hΛ2 ht2 hP2 hr2, mul_one]
  unfold firstEnd weightedEnd
  simp only [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype, smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, endRewardLaw_total P d _ Λ t1 hΛ ht1 hP hr, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hα i), hαsum, ENNReal.ofReal_one]

#print axioms endRewardLaw_total
#print axioms physical_twoBinLaw_univ

/-- Count-law inverse for the literal uniformized physical model.
Unlike the abstract count assembly, all atom, support, finite-measure
and row-normalization obligations are discharged here. The one remaining
physical analytic obligation is the density-profile construction for the
single-bin actual reward laws. -/
theorem uniformized_homogeneous_inverse {T : Type*} [Fintype T] [DecidableEq T]
    [MeasurableSpace T] [MeasurableSingletonClass T]
    (t1 t2 Λ Λ' : ℝ) (ht1 : 0 < t1) (ht2 : 0 < t2)
    (hΛ : 0 ≤ Λ) (hΛ' : 0 ≤ Λ')
    (P : S → S → ℝ) (P' : T → T → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hP' : ∀ i j, 0 ≤ P' i j)
    (hr : ∀ i, ∑ j, P i j = 1) (hr' : ∀ i, ∑ j, P' i j = 1)
    (d : S → ℝ) (d' : T → ℝ) (hd : Function.Injective d) (hd' : Function.Injective d')
    (hd0 : ∀ i, 0 ≤ d i) (hd0' : ∀ j, 0 ≤ d' j)
    (α : S → ℝ) (α' : T → ℝ) (hα : ∀ i, 0 < α i) (hα' : ∀ j, 0 < α' j)
    (R : RowDensityData t2 d (generator P Λ) (fun i => rewardLaw P d i Λ t2))
    (R' : RowDensityData t2 d' (generator P' Λ') (fun j => rewardLaw P' d' j Λ' t2))
    (hcount : ∀ k : Fin 2 →₀ ℕ,
      realCountMass (twoBinLaw (firstEnd P d α Λ t1) (fun i => rewardLaw P d i Λ t2)) k =
      realCountMass (twoBinLaw (firstEnd P' d' α' Λ' t1) (fun j => rewardLaw P' d' j Λ' t2)) k) :
    ∃ e : S ≃ T, (∀ i, d i = d' (e i) ∧ α i = α' (e i)) ∧
      ∀ i j, generator P Λ i j = generator P' Λ' (e i) (e j) := by
  let F := firstEnd P d α Λ t1
  let F' := firstEnd P' d' α' Λ' t1
  let G : S → Measure ℝ := fun i => rewardLaw P d i Λ t2
  let G' : T → Measure ℝ := fun j => rewardLaw P' d' j Λ' t2
  have : ∀ i, IsFiniteMeasure (F i) :=
    fun i => firstEnd_finite P d α i Λ t1 hΛ ht1 hP hr
  have : ∀ j, IsFiniteMeasure (F' j) :=
    fun j => firstEnd_finite P' d' α' j Λ' t1 hΛ' ht1 hP' hr'
  have : ∀ i, IsFiniteMeasure (G i) :=
    fun i => rewardLaw_finite P d i Λ t2 hΛ ht2 hP hr
  have : ∀ j, IsFiniteMeasure (G' j) :=
    fun j => rewardLaw_finite P' d' j Λ' t2 hΛ' ht2 hP' hr'
  have : IsFiniteMeasure (twoBinLaw F G) := twoBinLaw_finite F G
  have : IsFiniteMeasure (twoBinLaw F' G') := twoBinLaw_finite F' G'
  let B : ℝ := (∑ i, d i) + (∑ j, d' j)
  have hB : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun i _ => hd0 i)
    (Finset.sum_nonneg fun j _ => hd0' j)
  have hdB (i : S) : d i ≤ B := (Finset.single_le_sum (fun j _ => hd0 j)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hd0' j))
  have hdB' (j : T) : d' j ≤ B := (Finset.single_le_sum (fun i _ => hd0' i)
    (Finset.mem_univ j)).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hd0 i))
  let M := max t1 t2 * B
  have h1M : t1*B ≤ M := mul_le_mul_of_nonneg_right (le_max_left _ _) hB
  have h2M : t2*B ≤ M := mul_le_mul_of_nonneg_right (le_max_right _ _) hB
  have hSup := twoBinLaw_support_box F G M
    (fun i => support_of_larger _ h1M (firstEnd_support P d B hd0 hdB α i Λ t1))
    (fun i => support_of_larger _ h2M (rewardLaw_support P d B hd0 hdB i Λ t2))
  have hSup' := twoBinLaw_support_box F' G' M
    (fun j => support_of_larger _ h1M (firstEnd_support P' d' B hd0' hdB' α' j Λ' t1))
    (fun j => support_of_larger _ h2M (rewardLaw_support P' d' B hd0' hdB' j Λ' t2))
  exact homogeneous_generator_and_start_eq M t1 t2 ht1 ht2 F G F' G'
    d d' hd hd' (generator P Λ) (generator P' Λ') R R' α α' hα hα'
    (firstEnd_atoms P d hd α hα Λ t1 hΛ ht1 hP)
    (firstEnd_atoms P' d' hd' α' hα' Λ' t1 hΛ' ht1 hP')
    (firstEnd_atom_mass P d hd α hα Λ t1 hΛ ht1 hP)
    (firstEnd_atom_mass P' d' hd' α' hα' Λ' t1 hΛ' ht1 hP')
    (fun i => rewardLaw_univ P d i Λ t2 hΛ ht2 hP hr)
    (fun j => rewardLaw_univ P' d' j Λ' t2 hΛ' ht2 hP' hr')
    hSup hSup' hcount

#print axioms uniformized_homogeneous_inverse

#print axioms firstEnd_support
#print axioms twoBinLaw_support_box
#print axioms firstEnd_finite
#print axioms rewardLaw_finite
#print axioms twoBinLaw_finite

#print axioms rewardLaw_univ
#print axioms firstEnd_atoms
#print axioms firstEnd_atom_mass
#print axioms reward_bounds
#print axioms rewardLaw_support
#print axioms endRewardLaw_support
end
end OraclePhysical


open Filter
open scoped Topology Nat
namespace OracleSeries
/-- Pointwise continuity at one point persists under a globally summable
majorant even if none of the summands are globally continuous. -/
theorem tsum_continuousAt (f : ℕ → ℝ → ℝ) (v : ℕ → ℝ) (x0 : ℝ)
    (hc : ∀ n, ContinuousAt (f n) x0) (hs : Summable v)
    (hb : ∀ n x, ‖f n x‖ ≤ v n) :
    ContinuousAt (fun x => ∑' n, f n x) x0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hu := (Metric.tendstoUniformly_iff.mp (tendstoUniformly_tsum_nat hs hb)) (ε/3) (by positivity)
  obtain ⟨N,hN⟩ := hu.exists
  have hcfin : ∀ S : Finset ℕ, ContinuousAt (fun x => ∑ i ∈ S, f i x) x0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuousAt_const
    | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hc a).add ih
  obtain ⟨δ,hδ,hδp⟩ := (Metric.continuousAt_iff.mp (hcfin (Finset.range N))) (ε/3) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro x hx
  have h1 := hN x
  have h2 := hδp hx
  have h3 := hN x0
  calc
    dist (∑' n, f n x) (∑' n, f n x0) ≤
       dist (∑' n, f n x) (∑ i ∈ Finset.range N, f i x) +
       dist (∑ i ∈ Finset.range N, f i x) (∑ i ∈ Finset.range N, f i x0) +
       dist (∑' n, f n x0) (∑ i ∈ Finset.range N, f i x0) := by
         have ha := dist_triangle (∑' n, f n x) (∑ i ∈ Finset.range N, f i x) (∑' n, f n x0)
         have hb' := dist_triangle (∑ i ∈ Finset.range N, f i x) (∑ i ∈ Finset.range N, f i x0) (∑' n, f n x0)
         rw [dist_comm (∑' n, f n x0)]
         linarith
    _ < ε := by linarith

/-- The actual combinatorial exponential majorant, indexed by m=k−1.
A path count N^(m+1), rate product M^(m+1), and simplex volume t^m/m!. -/
theorem summable_path_majorant (N M t δ : ℝ) :
    Summable (fun m : ℕ => N^(m+1) * M^(m+1) * t^m / ((m.factorial : ℝ) * δ)) := by
  have hs := (Real.summable_pow_div_factorial (N*M*t)).mul_left (N*M/δ)
  apply hs.congr
  intro m
  rw [pow_succ N, pow_succ M, mul_pow, mul_pow]
  by_cases hδ : δ = 0
  · simp [hδ]
  · have hm : (m.factorial : ℝ) ≠ 0 := by positivity
    field_simp

theorem higher_jump_sum_continuous (f : ℕ → ℝ → ℝ) (N M t δ x0 : ℝ)
    (hc : ∀ m, ContinuousAt (f m) x0)
    (hb : ∀ m x, ‖f m x‖ ≤ N^(m+1) * M^(m+1) * t^m / ((m.factorial : ℝ) * δ)) :
    ContinuousAt (fun x => ∑' m, f m x) x0 :=
  tsum_continuousAt f _ _ hc (summable_path_majorant N M t δ) hb
end OracleSeries
#print axioms OracleSeries.tsum_continuousAt
#print axioms OracleSeries.summable_path_majorant
#print axioms OracleSeries.higher_jump_sum_continuous

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
namespace OracleRowSeries
noncomputable section

variable {W : ℕ → Type*} [∀ n, Fintype (W n)]

theorem density_sum_countable {ι : Type*} [Countable ι]
    (f : ι → ℝ → ℝ) (hm : ∀ i, Measurable (f i))
    (hp : ∀ i x, 0 ≤ f i x) (hs : ∀ x, Summable fun i => f i x) :
    (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (∑' i, f i x)) =
      Measure.sum (fun i => (volume : Measure ℝ).withDensity
        (fun x => ENNReal.ofReal (f i x))) := by
  have he : (fun x => ENNReal.ofReal (∑' i, f i x)) =
      ∑' i, fun x => ENNReal.ofReal (f i x) := by
    funext x
    rw [Pi.tsum_apply (Pi.summable.2 fun _ => CompleteLattice.summable)]
    exact ENNReal.ofReal_tsum_of_nonneg (fun i => hp i x) (hs x)
  rw [he, withDensity_tsum (fun i => (hm i).ennreal_ofReal)]

theorem density_sum_finite {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ) (hm : ∀ i, Measurable (f i))
    (hp : ∀ i x, 0 ≤ f i x) :
    (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (∑ i, f i x)) =
      ∑ i, (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f i x)) := by
  simpa only [tsum_fintype, Measure.sum_fintype] using
    density_sum_countable f hm hp (fun _ => (hasSum_fintype _).summable)

/-- Actual density of the countable sum of all finite-word submeasures. -/
theorem row_measure_density (f : (n : ℕ) → W n → ℝ → ℝ)
    (v : ℕ → ℝ) (hm : ∀ n w, Measurable (f n w))
    (hp : ∀ n w x, 0 ≤ f n w x)
    (hs : Summable v) (hb : ∀ n x, (∑ w, f n w x) ≤ v n) :
    (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (∑' n, ∑ w, f n w x)) =
      Measure.sum (fun n => ∑ w, (volume : Measure ℝ).withDensity
        (fun x => ENNReal.ofReal (f n w x))) := by
  classical
  have hp' : ∀ n x, 0 ≤ ∑ w, f n w x := fun n x =>
    Finset.sum_nonneg (fun w _ => hp n w x)
  have hmeas : ∀ n, Measurable (fun x => ∑ w, f n w x) := by
    intro n
    exact Finset.measurable_sum _ (fun w _ => hm n w)
  have hsum : ∀ x, Summable (fun n => ∑ w, f n w x) := by
    intro x
    exact Summable.of_nonneg_of_le (fun n => hp' n x) (fun n => hb n x) hs
  rw [density_sum_countable (fun n x => ∑ w, f n w x) hmeas hp' hsum]
  congr 1
  funext n
  exact density_sum_finite (f n) (hm n) (hp n)

/-- Split the entire density into one distinguished word at each length and
a remainder continuous at the target knot, with no assumed continuity of the
distinguished word. The uniform bound covers signed difference by positivity. -/
theorem row_series_split (f : (n : ℕ) → W n → ℝ → ℝ)
    (w0 : ∀ n, W n) (v : ℕ → ℝ) (x0 : ℝ)
    (hp : ∀ n w x, 0 ≤ f n w x)
    (hs : Summable v) (hb : ∀ n x, (∑ w, f n w x) ≤ v n)
    (hc : ∀ n w, w ≠ w0 n → ContinuousAt (f n w) x0) :
    ∃ R : ℝ → ℝ, ContinuousAt R x0 ∧ ∀ x,
      (∑' n, ∑ w, f n w x) = (∑' n, f n (w0 n) x) + R x := by
  classical
  let r (n : ℕ) (x : ℝ) := ∑ w ∈ (Finset.univ : Finset (W n)).erase (w0 n), f n w x
  have hnonneg : ∀ n x, 0 ≤ r n x := by
    intro n x
    exact Finset.sum_nonneg (fun w _ => hp n w x)
  have hdecomp : ∀ n x, ∑ w, f n w x = f n (w0 n) x + r n x := by
    intro n x
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ (w0 n))).symm
  have hrbound : ∀ n x, ‖r n x‖ ≤ v n := by
    intro n x
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg n x)]
    have H := hb n x
    rw [hdecomp] at H
    linarith [hp n (w0 n) x]
  have hfirst : ∀ n x, 0 ≤ f n (w0 n) x ∧ f n (w0 n) x ≤ v n := by
    intro n x
    have H := hb n x
    rw [hdecomp] at H
    exact ⟨hp _ _ _, by linarith [hnonneg n x]⟩
  have hrc : ∀ n, ContinuousAt (r n) x0 := by
    intro n
    have HH : ∀ T : Finset (W n), (∀ w ∈ T, w ≠ w0 n) →
        ContinuousAt (fun x => ∑ w ∈ T, f n w x) x0 := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp only [Finset.sum_empty]; exact continuousAt_const
      | @insert a T ha ih =>
          intro HT
          simp only [Finset.sum_insert ha]
          exact (hc n a (HT a (Finset.mem_insert_self _ _))).add
            (ih (fun w hw => HT w (Finset.mem_insert_of_mem hw)))
    exact HH _ (fun w hw => (Finset.mem_erase.mp hw).1)
  refine ⟨fun x => ∑' n, r n x, OracleSeries.tsum_continuousAt r v x0 hrc hs hrbound,?_⟩
  intro x
  have h1 : Summable (fun n => f n (w0 n) x) :=
    Summable.of_nonneg_of_le (fun n => (hfirst n x).1) (fun n => (hfirst n x).2) hs
  have h2 : Summable (fun n => r n x) :=
    Summable.of_nonneg_of_le (fun n => hnonneg n x)
      (fun n => by simpa [Real.norm_eq_abs, abs_of_nonneg (hnonneg n x)] using hrbound n x) hs
  simp_rw [hdecomp]
  exact h1.tsum_add h2

end
end OracleRowSeries
#print axioms OracleRowSeries.density_sum_countable
#print axioms OracleRowSeries.density_sum_finite
#print axioms OracleRowSeries.row_measure_density
#print axioms OracleRowSeries.row_series_split



open MeasureTheory Set
open scoped ENNReal BigOperators

namespace OraclePhysicalDensity
noncomputable section
open OraclePhysical OracleDensityCompare
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Exact mass of every constant virtual word, before summing over
Poisson lengths. -/
def constMass (P : S → S → ℝ) (i : S) (Λ t : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-Λ*t) * (Λ*t*P i i)^k / (k.factorial : ℝ))

omit [Fintype S] [DecidableEq S] [MeasurableSingletonClass S] in
/-- A constant path word contributes exactly its total mass as a Dirac
atom at the no-jump integrated reward. -/
theorem constant_reward_map (P : S → S → ℝ) (d : S → ℝ) (i : S) (Λ t : ℝ)
    (hΛ : 0 ≤ Λ) (ht : 0 < t) (hP : ∀ i j, 0 ≤ P i j) (k : ℕ) :
    (OracleLaw.pathMeasure P d i Λ t k (fun _ => i)).map Prod.fst =
      constMass P i Λ t k • Measure.dirac (t*d i) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs]
  have hmap : Measurable (fun u : Fin k → ℝ =>
      (OracleLaw.reward d i k (fun _ => i) t u, OracleLaw.endState i k (fun _ => i))) :=
    (OracleLaw.reward_continuous d i k _ t).measurable.prodMk measurable_const
  by_cases hm : t*d i ∈ s
  · have hpre : (fun u : Fin k → ℝ =>
        (OracleLaw.reward d i k (fun _ => i) t u, OracleLaw.endState i k (fun _ => i))) ⁻¹'
        (Prod.fst ⁻¹' s) = univ := by
      ext u
      simp [OracleLaw.reward_constant,hm]
    have heq : OracleLaw.pathMeasure P d i Λ t k (fun _ => i) (Prod.fst ⁻¹' s) =
        OracleLaw.pathMeasure P d i Λ t k (fun _ => i) univ := by
      unfold OracleLaw.pathMeasure
      rw [smul_apply, smul_apply, Measure.map_apply hmap (measurable_fst hs),
        Measure.map_apply hmap MeasurableSet.univ, hpre, preimage_univ]
    rw [heq, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem hm, mul_one,
      OracleLaw.pathMeasure_univ P d i Λ t hΛ ht hP, OracleWord.constant_word_weight]
    unfold constMass
    congr 1
    rw [mul_pow]
    ring
  · have hpre : (fun u : Fin k → ℝ =>
        (OracleLaw.reward d i k (fun _ => i) t u, OracleLaw.endState i k (fun _ => i))) ⁻¹'
        (Prod.fst ⁻¹' s) = ∅ := by
      ext u
      simp [OracleLaw.reward_constant,hm]
    unfold OracleLaw.pathMeasure
    rw [smul_apply, smul_eq_mul, Measure.map_apply hmap (measurable_fst hs),
      hpre, measure_empty, mul_zero, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs]
    simp [hm]

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem constMass_tsum (P : S → S → ℝ) (i : S) (Λ t : ℝ)
    (hΛ : 0 ≤ Λ) (ht : 0 < t) (hP : ∀ i j, 0 ≤ P i j) :
    ∑' k, constMass P i Λ t k = ENNReal.ofReal (Real.exp (t*generator P Λ i i)) := by
  unfold constMass
  have hp := hP i i
  have hs : HasSum (fun k : ℕ => Real.exp (-Λ*t) * (Λ*t*P i i)^k / (k.factorial : ℝ))
      (Real.exp (-Λ*t) * Real.exp (Λ*t*P i i)) := by
    simpa only [mul_div_assoc, Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (Λ*t*P i i)).mul_left (Real.exp (-Λ*t))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable, hs.tsum_eq,
    ← Real.exp_add]
  congr 2
  simp [generator]
  ring

omit [MeasurableSingletonClass S] in
/-- Density for every virtual word (including the empty word) may be
given as zero on constant words and actual Lebesgue density on all
other words. The sum is not postulated to be a measure: the following
theorem derives the exact row decomposition from each literal word law. -/
theorem reward_row_density_sum (P : S → S → ℝ) (d : S → ℝ) (i : S) (Λ t : ℝ)
    (hΛ : 0 ≤ Λ) (ht : 0 < t) (hP : ∀ i j, 0 ≤ P i j)
    (f : (k : ℕ) → (Fin k → S) → ℝ → ℝ)
    (hf0 : ∀ k x, f k (fun _ => i) x = 0)
    (hfn : ∀ k w x, 0 ≤ f k w x)
    (hfm : ∀ k w, Measurable (f k w))
    (v : ℕ → ℝ) (hsum : Summable v)
    (hb : ∀ k x, (∑ w : Fin k → S, f k w x) ≤ v k)
    (hword : ∀ k w, w ≠ (fun _ => i) →
      (OracleLaw.pathMeasure P d i Λ t k w).map Prod.fst =
        volume.withDensity (fun x => ENNReal.ofReal (f k w x))) :
    rewardLaw P d i Λ t = rowWithDensity (t*d i) (Real.exp (t*generator P Λ i i))
      (fun x => ∑' k, ∑ w : Fin k → S, f k w x) := by
  classical
  have hword_decomp (k : ℕ) (w : Fin k → S) :
      (OracleLaw.pathMeasure P d i Λ t k w).map Prod.fst =
        (if w = (fun _ => i) then constMass P i Λ t k else 0) • Measure.dirac (t*d i) +
          volume.withDensity (fun x => ENNReal.ofReal (f k w x)) := by
    by_cases h : w = (fun _ => i)
    · subst w
      simp [constant_reward_map P d i Λ t hΛ ht hP k, hf0]
    · rw [hword k w h]
      simp [h]
  ext s hs
  rw [rewardLaw, Measure.map_apply measurable_fst hs, OracleLaw.uniformizedLaw,
      Measure.sum_apply _ (measurable_fst hs)]
  simp_rw [Measure.sum_apply _ (measurable_fst hs), tsum_fintype]
  have hlevel (k : ℕ) :
      (∑ w : Fin k → S, OracleLaw.pathMeasure P d i Λ t k w (Prod.fst ⁻¹' s)) =
      constMass P i Λ t k * Measure.dirac (t*d i) s +
        ∑ w : Fin k → S, volume.withDensity (fun x => ENNReal.ofReal (f k w x)) s := by
    simp_rw [← Measure.map_apply measurable_fst hs, hword_decomp, add_apply, smul_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [Finset.sum_eq_single (fun _ => i)]
    · simp
    · intro w _ hw
      simp [hw]
    · simp
  simp_rw [hlevel]
  rw [tsum_add, ENNReal.tsum_mul_right, constMass_tsum P i Λ t hΛ ht hP,
    rowWithDensity, add_apply, smul_apply, smul_eq_mul]
  congr 1
  rw [OracleRowSeries.row_measure_density f v hfm hfn hsum hb,
    Measure.sum_apply _ hs]
  simp only [sum_apply]

/-- Assembly of the actual one-bin density profile once per-word
Lebesgue densities, a uniform summable majorant, ordinary word
continuity, and the special-word correction have been established.
Every remaining analytic hypothesis is a local physical density fact,
not an assumed inverse. -/
def rowDensityData_of_words (P : S → S → ℝ) (d : S → ℝ)
    (Λ t : ℝ) (hΛ : 0 ≤ Λ) (ht : 0 < t) (hP : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j = 1)
    (f : S → (k : ℕ) → (Fin k → S) → ℝ → ℝ)
    (v : S → ℕ → ℝ)
    (hf0 : ∀ i k x, f i k (fun _ => i) x = 0)
    (hfn : ∀ i k w x, 0 ≤ f i k w x)
    (hfm : ∀ i k w, Measurable (f i k w))
    (hvs : ∀ i, Summable (v i))
    (hb : ∀ i k x, (∑ w : Fin k → S, f i k w x) ≤ v i k)
    (hword : ∀ i k w, w ≠ (fun _ => i) →
      (OracleLaw.pathMeasure P d i Λ t k w).map Prod.fst =
        volume.withDensity (fun x => ENNReal.ofReal (f i k w x)))
    (hregular : ∀ i j, i ≠ j → ∀ k w, w ≠ (fun _ => j) →
      ContinuousAt (f i k w) (t*d j))
    (hspecial : ∀ i j, i ≠ j →
      ContinuousAt (fun x => (∑' k, f i k (fun _ => j) x) -
        OracleDensity.jumpDensity t (d i) (d j) (generator P Λ i j)
          (generator P Λ i i) (generator P Λ j j) x) (t*d j)) :
    RowDensityData t d (generator P Λ) (fun i => rewardLaw P d i Λ t) := by
  let F : S → ℝ → ℝ := fun i x => ∑' k, ∑ w : Fin k → S, f i k w x
  have hm (i : S) : Measurable (F i) :=
    Measurable.tsum (fun k => Finset.measurable_sum _ (fun w _ => hfm i k w))
  have hn (i : S) (x : ℝ) : 0 ≤ F i x :=
    tsum_nonneg fun k => Finset.sum_nonneg fun w _ => hfn i k w x
  have heq (i : S) : rewardLaw P d i Λ t =
      rowWithDensity (t*d i) (Real.exp (t*generator P Λ i i)) (F i) :=
    reward_row_density_sum P d i Λ t hΛ ht hP (f i) (hf0 i) (hfn i) (hfm i)
      (v i) (hvs i) (hb i) (hword i)
  have hi (i : S) : Integrable (F i) volume := by
    refine ⟨(hm i).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall (hn i))).mpr ?_⟩
    rw [← Measure.restrict_univ (μ := volume), ← withDensity_apply _ MeasurableSet.univ]
    calc
      _ ≤ rewardLaw P d i Λ t univ := by
        rw [heq, rowWithDensity, add_apply]
        exact le_add_of_nonneg_left bot_le
      _ = 1 := rewardLaw_univ P d i Λ t hΛ ht hP hrow
      _ < ∞ := ENNReal.one_lt_top
  refine ⟨F,hm,hn,hi,heq,?_⟩
  intro i j hij
  obtain ⟨r,hr,hdec⟩ := OracleRowSeries.row_series_split (f i) (fun _ _ => j)
    (v i) (t*d j) (hfn i) (hvs i) (hb i) (hregular i j hij)
  let g := fun x => (∑' k, f i k (fun _ => j) x) -
      OracleDensity.jumpDensity t (d i) (d j) (generator P Λ i j)
        (generator P Λ i i) (generator P Λ j j) x + r x
  refine ⟨g,(hspecial i j hij).add hr,?_⟩
  funext x
  change (∑' k, ∑ w : Fin k → S, f i k w x) = _
  rw [hdec]
  unfold g
  ring

#print axioms rowDensityData_of_words

#print axioms constant_reward_map
#print axioms constMass_tsum
#print axioms reward_row_density_sum

end
end OraclePhysicalDensity



open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace OracleCompleteInverse
noncomputable section
open OraclePhysical OraclePhysicalDensity OracleVirtualDensity OracleDensityCompare OracleAssembly OracleBox
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Zero-jump density is zero; the m+1-step virtual-word density is the
actual density proved by the affine section argument. -/
def fullDensity (P : S → S → ℝ) (d : S → ℝ) (hd : Function.Injective d)
    (i : S) (Λ t : ℝ) : (k : ℕ) → (Fin k → S) → ℝ → ℝ
  | 0, _, _ => 0
  | m+1, w, x => wordDensity P d hd i Λ t m w x

def fullMajorant (Λ t δ : ℝ) : ℕ → ℝ
  | 0 => 0
  | m+1 => Real.exp (-Λ*t) * Λ^(m+1) * δ⁻¹ * (t^m/(m.factorial : ℝ))

theorem fullMajorant_summable (Λ t δ : ℝ) : Summable (fullMajorant Λ t δ) := by
  apply (summable_nat_add_iff 1).mp
  exact wordDensity_majorant_summable Λ t δ

/-- Actual physical row density profiles: no statistical or inverse
assumption remains. The finite signature gap is derived from distinctness. -/
def uniformizedRowDensityData (P : S → S → ℝ) (d : S → ℝ)
    (hd : Function.Injective d) (Λ t : ℝ)
    (hΛ : 0 ≤ Λ) (ht : 0 < t) (hP : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, ∑ j, P i j = 1) :
    RowDensityData t d (generator P Λ) (fun i => rewardLaw P d i Λ t) := by
  classical
  let δ := Classical.choose (exists_gap d hd)
  have hδ := (Classical.choose_spec (exists_gap d hd)).1
  have hGap := (Classical.choose_spec (exists_gap d hd)).2
  let f := fun i => fullDensity P d hd i Λ t
  let v : S → ℕ → ℝ := fun _ => fullMajorant Λ t δ
  have hc (i : S) (k : ℕ) (x : ℝ) : f i k (fun _ => i) x = 0 := by
    cases k with
    | zero => rfl
    | succ m => simp [f, fullDensity, wordDensity]
  have hn (i : S) (k : ℕ) (w : Fin k → S) (x : ℝ) : 0 ≤ f i k w x := by
    cases k with
    | zero => simp [f, fullDensity]
    | succ m => exact wordDensity_nonneg P d hd i Λ t m w x hΛ hP
  have hm (i : S) (k : ℕ) (w : Fin k → S) : Measurable (f i k w) := by
    cases k with
    | zero => exact measurable_const
    | succ m => exact wordDensity_measurable P d hd i Λ t m w
  have hv (i : S) : Summable (v i) := fullMajorant_summable Λ t δ
  have hb (i : S) (k : ℕ) (x : ℝ) : (∑ w : Fin k → S, f i k w x) ≤ v i k := by
    cases k with
    | zero => simp [f, fullDensity, v, fullMajorant]
    | succ m => exact wordDensity_sum_bound P d hd i Λ t δ m x hΛ ht hP hr hδ hGap
  have hw (i : S) (k : ℕ) (w : Fin k → S) (hw : w ≠ (fun _ => i)) :
      (OracleLaw.pathMeasure P d i Λ t k w).map Prod.fst =
        volume.withDensity (fun x => ENNReal.ofReal (f i k w x)) := by
    cases k with
    | zero =>
      apply False.elim
      apply hw
      funext j
      exact Fin.elim0 j
    | succ m => exact word_density_measure P d hd i Λ t m w hΛ hP hw
  have hregular (i j : S) (hij : i ≠ j) (k : ℕ) (w : Fin k → S) (hw : w ≠ (fun _ => j)) :
      ContinuousAt (f i k w) (t*d j) := by
    cases k with
    | zero => exact continuousAt_const
    | succ m => exact wordDensity_nonspecial_continuous P d hd i j hij Λ t ht m w hw
  have hspecial (i j : S) (hij : i ≠ j) :
      ContinuousAt (fun x => (∑' k, f i k (fun _ => j) x) -
        OracleDensity.jumpDensity t (d i) (d j) (generator P Λ i j)
          (generator P Λ i i) (generator P Λ j j) x) (t*d j) := by
    have hsum (x : ℝ) : Summable (fun k => f i k (fun _ => j) x) :=
      Summable.of_nonneg_of_le (fun k => hn i k _ x)
        (fun k => (Finset.single_le_sum (f := fun w : Fin k → S => f i k w x)
          (fun w _ => hn i k w x) (Finset.mem_univ _)).trans (hb i k x)) (hv i)
    have hshift (x : ℝ) :
        ∑' k, f i k (fun _ => j) x =
          ∑' m, wordDensity P d hd i Λ t m (fun _ => j) x := by
      rw [(hsum x).tsum_eq_zero_add]
      simp [f, fullDensity]
    simpa [hshift, generator, hij] using
      special_word_correction_continuous P d hd i j hij Λ t ht
  exact rowDensityData_of_words P d Λ t hΛ ht hP hr f v hc hn hm hv hb hw hregular hspecial

/-- Full physical homogeneous count-law inverse for arbitrary positive
uniformization clocks and finite row-stochastic transition kernels.
All density, atom, support, finite measure, and normalization obligations
are discharged. Different candidate state sets, clocks, and distinct
unknown intensities are allowed. -/
theorem homogeneous_exact {T : Type*} [Fintype T] [DecidableEq T]
    [MeasurableSpace T] [MeasurableSingletonClass T]
    (t1 t2 Λ Λ' : ℝ) (ht1 : 0 < t1) (ht2 : 0 < t2)
    (hΛ : 0 ≤ Λ) (hΛ' : 0 ≤ Λ')
    (P : S → S → ℝ) (P' : T → T → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hP' : ∀ i j, 0 ≤ P' i j)
    (hr : ∀ i, ∑ j, P i j = 1) (hr' : ∀ i, ∑ j, P' i j = 1)
    (d : S → ℝ) (d' : T → ℝ) (hd : Function.Injective d) (hd' : Function.Injective d')
    (hd0 : ∀ i, 0 ≤ d i) (hd0' : ∀ j, 0 ≤ d' j)
    (α : S → ℝ) (α' : T → ℝ) (hα : ∀ i, 0 < α i) (hα' : ∀ j, 0 < α' j)
    (hcount : ∀ k : Fin 2 →₀ ℕ,
      realCountMass (twoBinLaw (firstEnd P d α Λ t1) (fun i => rewardLaw P d i Λ t2)) k =
      realCountMass (twoBinLaw (firstEnd P' d' α' Λ' t1) (fun j => rewardLaw P' d' j Λ' t2)) k) :
    ∃ e : S ≃ T, (∀ i, d i = d' (e i) ∧ α i = α' (e i)) ∧
      ∀ i j, generator P Λ i j = generator P' Λ' (e i) (e j) :=
  uniformized_homogeneous_inverse t1 t2 Λ Λ' ht1 ht2 hΛ hΛ' P P' hP hP' hr hr'
    d d' hd hd' hd0 hd0' α α' hα hα'
    (uniformizedRowDensityData P d hd Λ t2 hΛ ht2 hP hr)
    (uniformizedRowDensityData P' d' hd' Λ' t2 hΛ' ht2 hP' hr') hcount


/-- Original generator version, with no postulated choice of a
uniformization rate and no additional density/identification hypothesis. -/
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
  obtain ⟨hΛ,hP,hRow,hgen⟩ := canonical_uniformization_valid Q hQ hr
  obtain ⟨hΛ',hP',hRow',hgen'⟩ := canonical_uniformization_valid Q' hQ' hr'
  obtain ⟨e,he,hq⟩ := homogeneous_exact t1 t2 _ _ ht1 ht2 hΛ.le hΛ'.le _ _
    hP hP' hRow hRow' d d' hd hd' hd0 hd0' α α' hα hα' hcount
  exact ⟨e,he,fun i j => by simpa [hgen,hgen'] using hq i j⟩

#print axioms uniformizedRowDensityData
#print axioms homogeneous_exact
#print axioms generator_homogeneous_exact

end
end OracleCompleteInverse
