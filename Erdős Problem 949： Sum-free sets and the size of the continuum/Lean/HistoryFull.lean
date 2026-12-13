import HistoryShrink
import HistoryCompress
import HistoryFresh
import HistoryInvariant

namespace E949.History
open E949.Restriction E949.Restriction.Padding Relation

variable {α : Type} [LinearOrder α] [OrderBot α]

def fullMove (X Y : Frame α) : Prop := Move (full X) (full Y)
def fullGood (X : Frame α) : Prop := Good (full X)
def fullTracks (Y : State α) (X : Frame α) : Prop :=
  ∃ f send, Extension (full X) Y f send

theorem full_simulation :
    Simulates (Move (α := α)) fullMove fullGood fullTracks := by
  intro Y X Z tr cond move
  obtain ⟨f,send,e⟩ := tr
  have g : Good (full X) := cond.initial
  have saved := carried_next (e.promote g) e.saved move
  have ez := trim_extension saved
  have first : Move (full X) Z := e.first_move g move
  have next : fullMove X (trimFrame Z) :=
    ez.compress_move (fun _ => rfl) (fun _ _ => rfl) rfl first
  exact ⟨trimFrame Z, ReflTransGen.single next, keep Z, extendZero Z, ez⟩

theorem tracks_self (X : Frame α) : fullTracks (full X) X := by
  refine ⟨id,id,rfl,Function.injective_id,?_,?_,?_,?_⟩
  · exact ⟨fun _ _ => rfl, fun _ i h => False.elim (h ⟨i,rfl⟩)⟩
  · refine ⟨fun _ _ _ _ => Iff.rfl,?_,fun _ _ _ _ _ _ _ => Iff.rfl⟩
    intro i _ D _
    simp only [Finset.image_id,id_eq]
  · simp
  · simp

/-- With a full initial state one may work solely with full targets. This
    avoids silently dropping relabellings through larger ambient types. -/
theorem full_condition_iff (X : Frame α) :
    Condition Move Good (full X) ↔ Condition fullMove fullGood X := by
  constructor
  · intro hold Y path
    have lift : ReflTransGen Move (full X) (full Y) := by
      induction path with
      | refl => exact .refl
      | tail _ step ih => exact ih.tail step
    exact hold lift
  · intro h
    refine full_simulation.liftCondition ?_ (tracks_self X) h
    rintro _ _ ⟨_,_,e⟩ g
    exact e.promote g

#print axioms full_simulation
#print axioms full_condition_iff
end E949.History

