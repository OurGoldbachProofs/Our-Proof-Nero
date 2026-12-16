import Q473Plus.Cad.SkolemFormula

namespace Q473Plus.Cad.Skolem
variable {α : Type} [DecidableEq α]

def Formula.support : Formula α → Finset α
  | .atom a => {a}
  | .top => ∅
  | .neg p => p.support
  | .«conj» p q => p.support ∪ q.support
  | .«disj» p q => p.support ∪ q.support
  | .«imp» p q => p.support ∪ q.support
  | .«iff» p q => p.support ∪ q.support

theorem Formula.eval_congr (p : Formula α) (u v : α → Bool)
    (h : ∀ a ∈ p.support, u a = v a) : eval u p = eval v p := by
  induction p with
  | atom a => exact h a (Finset.mem_singleton_self _)
  | top => rfl
  | neg p hp => rw [eval, eval, hp h]
  | «conj» p q hp hq =>
    simp only [support, Finset.mem_union] at h
    rw [eval, eval, hp (fun a ha => h a (.inl ha)), hq (fun a ha => h a (.inr ha))]
  | «disj» p q hp hq =>
    simp only [support, Finset.mem_union] at h
    rw [eval, eval, hp (fun a ha => h a (.inl ha)), hq (fun a ha => h a (.inr ha))]
  | «imp» p q hp hq =>
    simp only [support, Finset.mem_union] at h
    rw [eval, eval, hp (fun a ha => h a (.inl ha)), hq (fun a ha => h a (.inr ha))]
  | «iff» p q hp hq =>
    simp only [support, Finset.mem_union] at h
    rw [eval, eval, hp (fun a ha => h a (.inl ha)), hq (fun a ha => h a (.inr ha))]

def vars (c : ℕ → Formula α) (n : ℕ) : Finset α :=
  (Finset.range n).biUnion (fun i => (c i).support)

def test (c : ℕ → Formula α) (n : ℕ) : Bool :=
  decide (¬ ∃ s ∈ (vars c n).powerset, ∀ i ∈ Finset.range n,
    Formula.eval (fun a => decide (a ∈ s)) (c i) = true)

theorem test_spec (c : ℕ → Formula α) (n : ℕ) :
    test c n = true ↔ ¬ ∃ v, ∀ i < n, Formula.eval v (c i) = true := by
  rw [test, decide_eq_true_eq]
  apply not_congr
  constructor
  · rintro ⟨s, _, hs⟩
    exact ⟨fun a => decide (a ∈ s), fun i hi => hs i (Finset.mem_range.mpr hi)⟩
  · rintro ⟨v, hv⟩
    refine ⟨(vars c n).filter (fun a => v a = true),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    intro i hi
    refine Eq.trans (Formula.eval_congr (c i) _ v ?_) (hv i (Finset.mem_range.mp hi))
    intro a ha
    have hain : a ∈ vars c n := Finset.mem_biUnion.mpr ⟨i, hi, ha⟩
    simp [hain]

end Q473Plus.Cad.Skolem

