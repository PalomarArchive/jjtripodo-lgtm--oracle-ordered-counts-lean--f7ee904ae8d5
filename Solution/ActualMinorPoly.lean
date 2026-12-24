module
public import Solution.ClearedColumns
public import Solution.TraceTuple

@[expose] public section

namespace OracleActualMinorPolynomials
open MvPolynomial Matrix OraclePairPolynomial OracleClearedColumns OracleGramDescent OracleTracePower OracleSpectral
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0

def Terms (n : Bool → ℕ) := Σ b : Bool, Fin (n b+1) × Fin (n b+1)
instance (n) : Fintype (Terms n) := inferInstanceAs (Fintype (Σ b : Bool, Fin (n b+1) × Fin (n b+1)))

def Slots {r : ℕ} (n : Bool → ℕ) (pat : Fin r → Bool) (q : Fin r × Fin 2) :=
  Fin (n (pat q.1)+1)

instance {r} (n : Bool → ℕ) (pat : Fin r → Bool) (q : Fin r × Fin 2) :
    Fintype (Slots n pat q) := inferInstanceAs (Fintype (Fin (n (pat q.1)+1)))

def termEquiv (n : Bool → ℕ) (r : ℕ) :
    (Fin r → Terms n) ≃ (Σ pat : Fin r → Bool, ∀ q : Fin r × Fin 2, Slots n pat q) where
  toFun e := ⟨fun j => (e j).1, fun q => if q.2=0 then (e q.1).2.1 else (e q.1).2.2⟩
  invFun v j := ⟨v.1 j, v.2 (j,0),v.2 (j,1)⟩
  left_inv e := by
    funext j
    change (⟨(e j).1,(if (0:Fin 2)=0 then (e j).2.1 else (e j).2.2, if (1:Fin 2)=0 then (e j).2.1 else (e j).2.2)⟩ : Terms n) = e j
    rcases e j with ⟨b,i,k⟩
    rfl
  right_inv v := by
    rcases v with ⟨pat,a⟩
    change (⟨pat,fun q => if q.2=0 then a (q.1,0) else a (q.1,1)⟩ : Σ pat : Fin r → Bool, ∀ q : Fin r × Fin 2, Slots n pat q) = ⟨pat,a⟩
    apply congrArg (Sigma.mk pat)
    funext q
    rcases q with ⟨j,b⟩
    fin_cases b <;> rfl

def slotRename {r : ℕ} (j : Fin r) (i : Fin 3) : Option (Fin r × Fin 2) :=
  if i = 0 then none else if i=1 then some (j,0) else some (j,1)

def symbolicMatrix {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) {r : ℕ}
    (pat : Fin r → Bool) : Matrix (Fin r) (Fin r) (MvPolynomial (Option (Fin r × Fin 2)) ℂ) :=
  fun k j => rename (slotRename j) (Bpoly (m (pat j)) r k)

def slotPower {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) {r : ℕ}
    (pat : Fin r → Bool) (q : Fin r × Fin 2) (k : ℕ) : Polynomial ℂ :=
  if q.2=0 then tracePower (m (pat q.1)).A (m (pat q.1)).B k
    else tracePower (m (pat q.1)).C (m (pat q.1)).D k

def Tpoly {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) (r v : ℕ) : Polynomial ℂ :=
  ∑ pat : Fin r → Bool, detPowerDescent (slotPower m pat) (symbolicMatrix m pat) (2*v)

theorem Tpoly_degree {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) (N r v : ℕ)
    (hn : ∀ b, n b ≤ N) :
    (Tpoly m r v).natDegree ≤ 2*v*(r*((2*r-1)*(N+N))) := by
  unfold Tpoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro pat _
  have hS (q : Fin r × Fin 2) (k : ℕ) : (slotPower m pat q k).natDegree ≤ k := by
    unfold slotPower
    split_ifs <;> exact tracePower_degree _ _ _
  have hB (i j : Fin r) : ((symbolicMatrix m pat) i j).totalDegree ≤ (2*r-1)*(N+N) :=
    (totalDegree_rename_le _ _).trans ((Bpoly_degree (m (pat j)) r i).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add (hn (pat j)) (hn (pat j)))))
  simpa using detPowerDescent_degree (slotPower m pat) hS (symbolicMatrix m pat)
    ((2*r-1)*(N+N)) (2*v) hB

def rootSlot {n : Bool → ℕ} {r : ℕ} (pat : Fin r → Bool)
    (z w : ∀ b, Fin (n b+1) → ℂ) (q : Fin r × Fin 2) (i : Slots n pat q) : ℂ :=
  if q.2=0 then z (pat q.1) i else w (pat q.1) i

def numericMatrix {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) (u : ℂ)
    (z w : ∀ b, Fin (n b+1) → ℂ) {r : ℕ} (e : Fin r → Terms n) :
    Matrix (Fin r) (Fin r) ℂ :=
  fun k j => eval (point3 u (z (e j).1 (e j).2.1) (w (e j).1 (e j).2.2))
    (Bpoly (m (e j).1) r k)

theorem symbolic_numeric {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) (u : ℂ)
    (z w : ∀ b, Fin (n b+1) → ℂ) {r : ℕ} (pat : Fin r → Bool) (a : ∀ q, Slots n pat q) :
    (symbolicMatrix m pat).map (eval (rootPoint u (rootSlot pat z w) a)) =
      numericMatrix m u z w ((termEquiv n r).symm ⟨pat,a⟩) := by
  ext k j
  change eval (rootPoint u (rootSlot pat z w) a) (rename (slotRename j) (Bpoly (m (pat j)) r k)) =
    eval (point3 u (z (pat j) (a (j,0))) (w (pat j) (a (j,1)))) (Bpoly (m (pat j)) r k)
  rw [eval_rename]
  have he : (rootPoint u (rootSlot pat z w) a) ∘ (slotRename j) =
      point3 u (z (pat j) (a (j,0))) (w (pat j) (a (j,1))) := by
    funext i
    fin_cases i <;> rfl
  rw [he]

theorem Tpoly_eval {n : Bool → ℕ} (m : ∀ b, PencilPair (n b)) (u : ℂ)
    (z w : ∀ b, Fin (n b+1) → ℂ)
    (hz : ∀ b, Function.Injective (z b)) (hw : ∀ b, Function.Injective (w b))
    (h1 : ∀ b i, ((m b).A+u • (m b).B).charpoly.IsRoot (z b i))
    (h2 : ∀ b i, ((m b).C+u • (m b).D).charpoly.IsRoot (w b i))
    (r v : ℕ) :
    (Tpoly m r v).eval u = ∑ e : Fin r → Terms n, ((numericMatrix m u z w e).det)^(2*v) := by
  have hS (pat : Fin r → Bool) (q : Fin r × Fin 2) (k : ℕ) :
      (slotPower m pat q k).eval u = ∑ i : Slots n pat q, rootSlot pat z w q i ^ k := by
    unfold slotPower rootSlot
    split_ifs with h
    · obtain ⟨U,hU⟩ := diagonalization_of_distinct_roots ((m (pat q.1)).A+u • (m (pat q.1)).B)
        (z (pat q.1)) (hz _) (h1 _)
      exact tracePower_roots _ _ _ _ U _ hU
    · obtain ⟨U,hU⟩ := diagonalization_of_distinct_roots ((m (pat q.1)).C+u • (m (pat q.1)).D)
        (w (pat q.1)) (hw _) (h2 _)
      exact tracePower_roots _ _ _ _ U _ hU
  unfold Tpoly
  rw [Polynomial.eval_finsetSum]
  simp_rw [detPowerDescent_eval _ u _ (hS _),symbolic_numeric]
  calc
    _ = ∑ a : (Σ pat : Fin r → Bool, ∀ q : Fin r × Fin 2, Slots n pat q),
      ((numericMatrix m u z w ((termEquiv n r).symm a)).det)^(2*v) := (Fintype.sum_sigma _).symm
    _ = _ := Equiv.sum_comp (termEquiv n r).symm
      (fun e : Fin r → Terms n => ((numericMatrix m u z w e).det)^(2*v))

#print axioms Tpoly_degree
#print axioms Tpoly_eval
end
end OracleActualMinorPolynomials
