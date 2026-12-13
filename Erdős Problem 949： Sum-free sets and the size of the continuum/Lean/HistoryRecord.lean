import HistoryContext
import HistoryControlStep
import HistoryCreate
import HistoryTrace
import HistoryLocatedMixed
import HistoryMoveIff
import PairInitialSafe
import OriginalShapeProfile
import OriginalShapeBridge
namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical
variable {α : Type} [LinearOrder α] [OrderBot α]
  {I X Y : Frame α} {src : X.coord → I.coord} {fold : Y.coord → X.coord}
  {side : I.coord → Option Bool}

variable {A B : Set (I.coord → ℚ)} {x y : I.coord → ℚ} {xi eta zeta : I.coord}
  {l r : X.coord → Y.coord}
  {left right : (X.coord → ℚ) → (Y.coord → ℚ)}

structure Invariant (I X : Frame α) (src : X.coord → I.coord)
    (side : I.coord → Option Bool) (xi : I.coord) (y : I.coord → ℚ) : Prop where
  good : Good (full X)
  pureCond : Condition Move Good (full (pureFrame X (side ∘ src)))
  graph : ∃ edge, Valid X edge src (admissibleSources side xi)
  loc : Located I X src side
  origins : HasOrigins I X src side
  ctrl : Control X src side xi
  safe : MixedPSafe X src side xi y

variable (c : Context I side A B x y xi eta zeta)
include c

theorem invariant_initial (ctrl : Control I id side xi)
    (cond : Condition Move Good (full (pureFrame I side))) :
    Invariant I I id side xi y := by
  refine ⟨c.good,cond,⟨_,valid_initial I (admissibleSources side xi) ?_⟩,
    located_initial _ _,origins_initial _ _,ctrl,mixedP_initial c.g c.spec⟩
  intro a b k h
  refine ⟨?_,?_,?_⟩
  · intro root
    by_contra n
    have sep : (side a = some false ∧ side b = some true) ∨
        (side a = some true ∧ side b = some false) := by
      revert n
      generalize side a = v
      generalize side b = w
      cases v with
      | none => simp [together]
      | some i =>
        cases w with
        | none => simp [together]
        | some j => cases i <;> cases j <;> simp [together]
    apply not_le_of_gt (show rank I.ht I.pair {a,b} < I.ht k from h)
    rcases sep with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact c.cross a ha b hb k root
    · rw [Finset.pair_comm]
      exact c.cross b hb a ha k root
  · intro e hb
    subst a
    exact (not_lt_of_ge (c.seed.pair b hb k)) h
  · intro e ha
    subst b
    unfold low at h
    rw [Finset.pair_comm] at h
    exact (not_lt_of_ge (c.seed.pair a ha k)) h

theorem Invariant.profiles (inv : Invariant I X src side xi y) :
    ∀ p j U, Danger X p j U → Mixed (side ∘ src) p → PairProfile X src side xi y p j := by
  obtain ⟨_,valid⟩ := inv.graph
  intro p j U d m
  exact inv.loc.pair_profile c.seed c.g c.spec c.good c.cross valid inv.good d m

theorem Invariant.shapes (inv : Invariant I X src side xi y) :
    ∀ w ∈ X.spectrum, Mixed (side ∘ src) w → Shape X src side xi x y w :=
  fun w hw m => (inv.origins w hw m).shape c.seed c.g c.spec c.good c.cross

#print axioms invariant_initial
#print axioms Invariant.profiles
#print axioms Invariant.shapes
end E949.History
