import HistoryMirror
import HistoryCompose

namespace E949.External
open E949.Restriction E949.Restriction.Padding E949.History
open scoped Classical
variable {ι α : Type} [LinearOrder α] [OrderBot α] {P Q : Piece ι}
    {K : Data ι α} {f : ↥P.coords → ↥Q.coords}
    {send : (↥P.coords → ℚ) → (↥Q.coords → ℚ)}

theorem Mirror.move (m : Mirror K P Q f send) (clear : Clear K P Q) (high : High K P Q)
    (p : Carried P.coords P.spectrum) (q : Carried Q.coords Q.spectrum) :
    Move (full (frame K P)) (full (frame K (combine P Q))) := by
  have subL : P.coords ⊆ (combine P Q).coords := Set.subset_union_left
  have subR : Q.coords ⊆ (combine P Q).coords := Set.subset_union_right
  refine ⟨inL P Q,inR P Q ∘ f,pad P (combine P Q),pad Q (combine P Q) ∘ send,
    labels subL,m.ext.labels.compose (labels subR),inc_branch K subL,
    m.ext.branch.compose (inc_branch K subR) m.ext.injective (fun _ _ => Set.mem_univ _),
    ?_,Or.inl ⟨m.copy clear high,?_⟩⟩
  · ext z
    constructor
    · intro _
      rcases (show z.val ∈ P.coords ∪ Q.coords from z.property) with hz|hz
      · exact Or.inl ⟨⟨z.val,hz⟩,Set.mem_univ _,Subtype.ext rfl⟩
      · obtain ⟨i,hi⟩ := m.onto (⟨z.val,hz⟩ : ↥Q.coords)
        refine Or.inr ⟨i,Set.mem_univ _,?_⟩
        exact congrArg (inR P Q) hi
    · exact fun _ => Set.mem_univ _
  · have right : pad Q (combine P Q) '' (frame K Q).spectrum =
        (pad Q (combine P Q) ∘ send) '' (frame K P).spectrum := by
      have h : (frame K Q).spectrum = send '' (frame K P).spectrum := m.ext.spec
      rw [h,Set.image_image]
      <;> rfl
    change pull (Subtype.val : ↥(combine P Q).coords → ι) '' (P.spectrum ∪ Q.spectrum) =
      pad P (combine P Q) '' (frame K P).spectrum ∪
        (pad Q (combine P Q) ∘ send) '' (frame K P).spectrum
    rw [← right, pad_image K subL p, pad_image K subR q,Set.image_union]

theorem Mirror.valid_union (m : Mirror K P Q f send)
    (p : Valid K P) (q : Valid K Q) (clear : Clear K P Q) (high : High K P Q) :
    Valid K (combine P Q) := by
  have move := m.move clear high p.1 q.1
  exact ⟨carried_combine p.1 q.1,move_syntax p.2.1 move,p.2.2.next move⟩

theorem Mirror.compatible (m : Mirror K P Q f send)
    (p : Valid K P) (q : Valid K Q) (clear : Clear K P Q) (high : High K P Q) :
    Compatible K P Q :=
  ⟨combine P Q,m.valid_union p q clear high,m.strengthens p.1 q.1⟩

#print axioms Mirror.move
#print axioms Mirror.compatible
end E949.External
