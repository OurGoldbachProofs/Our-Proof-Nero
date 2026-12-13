import HistoryCode

namespace E949.Restriction.Padding
open E949.Syntax949

variable {α R : Type} [LinearOrder α] [OrderBot α] [Countable R]
    {X Y : Frame α}

/-- A label for each root coordinate. Unmarked private coordinates use none. -/
abbrev MarkedCode (R : Type) := Σ c : Code, Fin c.1 → Option R

def Marks (k : MarkedCode R) (X : Frame α) (mark : X.coord → Option R) : Prop :=
  ∃ a : Fin k.1.1 ≃ X.coord, table X a = k.1.2.1 ∧
    pull a '' X.spectrum = eval k.1.2.2.1 k.1.1 k.1.2.2.2 ∧
    ∀ i, mark (a i) = k.2 i

theorem HasSyntax.mark (h : HasSyntax X) (label : X.coord → Option R) :
    ∃ k, Marks k X label := by
  obtain ⟨c,a,ht,hs⟩ := hasSyntax_iff.mp h
  exact ⟨⟨c,label ∘ a⟩,a,ht,hs,fun _ => rfl⟩

theorem same_mark {k : MarkedCode R} {lab : X.coord → Option R} {lab' : Y.coord → Option R}
    (x : Marks k X lab) (y : Marks k Y lab') :
    ∃ f send, Extension (⟨X,Set.univ⟩ : State α) (⟨Y,Set.univ⟩ : State α) f send ∧
      ∀ i, lab' (f i) = lab i := by
  obtain ⟨a,ha,sa,la⟩ := x
  obtain ⟨b,hb,sb,lb⟩ := y
  refine ⟨_,_,extension_of_table a b (ha.trans hb.symm) (sa.trans sb.symm),?_⟩
  intro i
  change lab' (b (a.symm i)) = lab i
  rw [lb, ← la, a.apply_symm_apply]

theorem thin_root {I : Type*} (large : ¬ Countable I)
    (family : I → Frame α) (label : ∀ i, (family i).coord → Option R)
    (syntaxOf : ∀ i, HasSyntax (family i)) :
    ∃ W : Set I, ¬ W.Countable ∧ ∀ i ∈ W, ∀ j ∈ W, ∃ f send,
      Extension (⟨family i,Set.univ⟩ : State α) (⟨family j,Set.univ⟩ : State α) f send ∧
      ∀ a, label j (f a) = label i a := by
  choose key hit using fun i => (syntaxOf i).mark (label i)
  let fiber := fun k : MarkedCode R => {i : I | key i = k}
  have c : Countable Code := countable_code
  have cm : Countable (MarkedCode R) := by unfold MarkedCode; infer_instance
  have someLarge : ∃ k, ¬ (fiber k).Countable := by
    by_contra! small
    have all : (Set.univ : Set I).Countable := by
      apply (Set.countable_iUnion small).mono
      intro i _
      exact Set.mem_iUnion.mpr ⟨key i,rfl⟩
    exact large (Set.countable_univ_iff.mp all)
  obtain ⟨k,hk⟩ := someLarge
  refine ⟨fiber k,hk,?_⟩
  intro i hi j hj
  change key i = k at hi
  change key j = k at hj
  exact same_mark (k := k) (hi ▸ hit i) (hj ▸ hit j)

#print axioms thin_root
end E949.Restriction.Padding
