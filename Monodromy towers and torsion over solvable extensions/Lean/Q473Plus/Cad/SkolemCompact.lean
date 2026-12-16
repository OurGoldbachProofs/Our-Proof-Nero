import Q473Plus.Cad.SkolemFormula

namespace Q473Plus.Cad.Skolem
variable {α : Type}

theorem Formula.continuous_eval (p : Formula α) :
    Continuous (fun v : α → Bool => eval v p) := by
  induction p with
  | atom a => exact continuous_apply a
  | top => exact continuous_const
  | neg p hp => exact (continuous_of_discreteTopology (f := fun a : Bool => !a)).comp hp
  | «conj» p q hp hq =>
    exact (continuous_of_discreteTopology (f := fun x : Bool × Bool =>
      x.1 && x.2)).comp (hp.prodMk hq)
  | «disj» p q hp hq =>
    exact (continuous_of_discreteTopology (f := fun x : Bool × Bool =>
      x.1 || x.2)).comp (hp.prodMk hq)
  | «imp» p q hp hq =>
    exact (continuous_of_discreteTopology (f := fun x : Bool × Bool =>
      (!x.1) || x.2)).comp (hp.prodMk hq)
  | «iff» p q hp hq =>
    exact (continuous_of_discreteTopology (f := fun x : Bool × Bool =>
      x.1 == x.2)).comp (hp.prodMk hq)

theorem finite_refutation (c : ℕ → Formula α)
    (h : ¬ ∃ v, ∀ i, Formula.eval v (c i) = true) :
    ∃ n : ℕ, ¬ ∃ v, ∀ i < n, Formula.eval v (c i) = true := by
  let t : ℕ → Set (α → Bool) := fun n => {v | ∀ i < n, Formula.eval v (c i) = true}
  have closed : ∀ n, IsClosed (t n) := by
    intro n
    simp only [t, Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (Formula.continuous_eval (c i)) continuous_const
  by_contra hn
  have ne : ∀ n, (t n).Nonempty :=
    fun n => Classical.byContradiction fun he => hn ⟨n, he⟩
  have dec : ∀ n, t (n + 1) ⊆ t n :=
    fun _ _ hv i hi => hv i (Nat.lt_succ_of_lt hi)
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    t dec ne (closed 0).isCompact closed
  apply h
  refine ⟨v, fun i => ?_⟩
  have hi : v ∈ t (i + 1) := Set.mem_iInter.mp hv (i + 1)
  exact hi i (Nat.lt_succ_self i)

end Q473Plus.Cad.Skolem

