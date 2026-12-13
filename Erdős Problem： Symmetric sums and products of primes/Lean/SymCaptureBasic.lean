import SymDefs
open Filter Topology
namespace SymPrime
noncomputable section
open scoped Classical

theorem localEvent.mono {s t : Set ℕ} {ω : Ω} (h : localEvent s ω) (hst : s ⊆ t) :
    localEvent t ω := by
  obtain ⟨U,hU,ev⟩ := h
  refine ⟨U,hU,?_⟩
  filter_upwards [ev] with N hN
  exact fun k hk hsample => hst (hN k hk hsample)

theorem localEvent.all {ι : Type} [Finite ι] {s : ι → Set ℕ} {ω : Ω}
    (h : ∀ i, localEvent (s i) ω) : localEvent {k | ∀ i, k ∈ s i} ω := by
  unfold localEvent at h
  choose U hu ev using h
  refine ⟨⋂ i, U i,iInter_mem.mpr hu,?_⟩
  filter_upwards [eventually_all.mpr ev] with N hN
  exact fun k hk hsample i => hN i k hk (Set.mem_iInter.mp hsample i)

theorem p_ge (k : ℕ) : k ≤ p k := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ n =>
    induction n with
    | zero => exact (Nat.prime_nth_prime 0).pos
    | succ n ih =>
      apply Nat.succ_le_of_lt
      exact lt_of_le_of_lt ih (Nat.nth_strictMono Nat.infinite_setOfPred_prime
        (show n+1-1 < n+1+1-1 by omega))

#print axioms localEvent.all
#print axioms p_ge
end
end SymPrime
