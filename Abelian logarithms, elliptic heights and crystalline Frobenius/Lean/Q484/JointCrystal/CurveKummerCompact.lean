import Q484.Height.WeierstrassOpen

namespace Q484.JointCrystal
open Q484.Height

variable {I A : Type} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [T2Space A]

theorem curveKummer_compact (I : Type)
    (ha : ∀ m : ℕ, m ≠ 0 → Nat.card (killedBy m A) = m ^ 2) :
    IsCompact (adelicTate I A : Set (Nat.Primes → ℕ → I → A)) := by
  let S (l : Nat.Primes) (n : ℕ) (_ : I) : Set A := killedBy (l.val ^ (n+1)) A
  have hS (l : Nat.Primes) (n : ℕ) (i : I) : IsCompact (S l n i) := by
    have hn := pow_ne_zero (n+1) l.property.ne_zero
    letI : Finite (killedBy (l.val ^ (n+1)) A) :=
      Nat.finite_of_card_ne_zero (by rw [ha _ hn]; exact pow_ne_zero _ hn)
    exact (Set.toFinite (S l n i)).isCompact
  have hc := isCompact_pi_infinite (fun l : Nat.Primes =>
    isCompact_pi_infinite (fun n : ℕ => isCompact_pi_infinite (s := S l n) (hS l n)))
  apply hc.of_isClosed_subset
  · change IsClosed {x : Nat.Primes → ℕ → I → A | ∀ l i, (l.val • x l 0 i = 0) ∧
      ∀ n, l.val • x l (n+1) i = x l n i}
    simp only [Set.ofPred_forall, Set.ofPred_and]
    refine isClosed_iInter fun l => isClosed_iInter fun i =>
      (isClosed_eq ?_ continuous_const).inter (isClosed_iInter fun n => isClosed_eq ?_ ?_)
    all_goals fun_prop
  · intro x hx l n i
    change l.val ^ (n+1) • x l n i = 0
    induction n with
    | zero => simpa using (hx l i).1
    | succ n ih => rw [pow_succ, mul_smul, (hx l i).2 n, ih]

theorem curveKummer_finiteIndex
    (ha : ∀ m : ℕ, m ≠ 0 → Nat.card (killedBy m A) = m ^ 2)
    (U : AddSubgroup (adelicTate I A))
    (ho : IsOpen (U : Set (adelicTate I A))) : 0 < U.index := by
  letI : CompactSpace (adelicTate I A) := isCompact_iff_compactSpace.mp (curveKummer_compact I ha)
  letI : U.FiniteIndex := AddSubgroup.finiteIndex_iff_finite_quotient.mpr
    (U.quotient_finite_of_isOpen ho)
  exact AddSubgroup.index_pos

theorem curveKummer_discrete_index {B : Type} [AddCommGroup B]
    (ha : ∀ m : ℕ, m ≠ 0 → Nat.card (killedBy m B) = m ^ 2)
    (U : AddSubgroup (adelicTate I B))
    (ho : letI : TopologicalSpace B := ⊥
          IsOpen (U : Set (adelicTate I B))) : 0 < U.index := by
  letI : TopologicalSpace B := ⊥
  letI : DiscreteTopology B := ⟨rfl⟩
  exact curveKummer_finiteIndex ha U ho

end Q484.JointCrystal
