import Q484.Tensor.Rank

namespace Q484.Local

variable {F X Ξ Q Place : Type} [Field F] [Fintype X] [DecidableEq X]
    {K : Place → Type} [∀ v, Field (K v)] {unused : ℕ}

theorem wordUnused (ρ : ∀ v, F →+* K v)
    (base : Q → Matrix X X F) (original : ∀ v, Q → Matrix X X (K v))
    (word : Q → List Ξ) (U : Ξ → Matrix X X F) (V : ∀ v, Ξ → Matrix X X (K v))
    (cost : Ξ → ℕ) (hbase : ∀ q, base q = ((word q).map U).prod)
    (horig : ∀ v q, original v q = ((word q).map (V v)).prod)
    (hletter : ∀ v l, ((U l).map (ρ v) - V v l).rank ≤ cost l)
    (hcost : ∀ q, ((word q).map cost).sum ≤ unused) :
    ∀ v q, ((base q).map (ρ v) - original v q).rank ≤ unused := by
  intro v q
  rw [hbase, horig]
  have hm (w : List Ξ) : (ρ v).mapMatrix (w.map U).prod =
      (w.map fun l => (U l).map (ρ v)).prod := by
    induction w with
    | nil => simp
    | cons l w ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, map_mul, ih]
      rfl
  change ((ρ v).mapMatrix ((word q).map U).prod - _).rank ≤ unused
  rw [hm]
  have hs (w : List Ξ) :
      (w.map fun l => ((U l).map (ρ v) - V v l).rank).sum ≤ (w.map cost).sum := by
    induction w with
    | nil => exact le_rfl
    | cons l w ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (hletter v l) ih
  have hr := Q484.Tensor.wordCorrectionRank
    ((word q).map fun l => ((U l).map (ρ v), V v l))
  simp only [List.map_map, Function.comp_def] at hr
  exact hr.trans ((hs _).trans (hcost q))


theorem wordUnusedEval {R : Type} [CommRing R] (ρ : ∀ v, F →+* K v)
    (base : Q → Matrix X X F) (word : Q → List Ξ) (U : Ξ → Matrix X X F)
    (P : Ξ → Matrix X X R) (ψ : ∀ v, R →+* K v) (cost : Ξ → ℕ)
    (hbase : ∀ q, base q = ((word q).map U).prod)
    (hletter : ∀ v l, ((U l).map (ρ v) - (P l).map (ψ v)).rank ≤ cost l)
    (hcost : ∀ q, ((word q).map cost).sum ≤ unused) :
    ∀ v q, ((base q).map (ρ v) - (((word q).map P).prod).map (ψ v)).rank ≤ unused := by
  refine wordUnused ρ base (fun v q => (((word q).map P).prod).map (ψ v)) word U
    (fun v l => (P l).map (ψ v)) cost hbase ?_ hletter hcost
  intro v q
  change (ψ v).mapMatrix ((word q).map P).prod = _
  generalize word q = w
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, map_mul, ih]
    rfl

end Q484.Local
