import HistoryStep
import PairWeak
import PairStrong
import MarkerClose
namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical
variable {α : Type} [LinearOrder α] [OrderBot α]
  {I X Y : Frame α} {src : X.coord → I.coord} {fold : Y.coord → X.coord}
  {side : I.coord → Option Bool}

variable {A B : Set (I.coord → ℚ)} {x y : I.coord → ℚ} {xi eta zeta : I.coord}
  {l r : X.coord → Y.coord}
  {left right : (X.coord → ℚ) → (Y.coord → ℚ)}
variable (c : Context I side A B x y xi eta zeta)
include c


theorem Invariant.next (inv : Invariant I X src side xi y) (step : fullMove X Y) :
    ∃ src' : Y.coord → I.coord, Invariant I Y src' side xi y := by
  obtain ⟨l,r,left,right,hl,hr,bl,br,eq,kind⟩ := step
  have both : ∀ a : Y.coord, a ∈ Set.range l ∨ a ∈ Set.range r := by
    intro a
    change (Set.univ : Set Y.coord) = (l '' Set.univ) ∪ (r '' Set.univ) at eq
    have ha : a ∈ (Set.univ : Set Y.coord) := Set.mem_univ _
    rw [eq,Set.image_univ,Set.image_univ] at ha
    exact ha
  obtain ⟨edge,v⟩ := inv.graph
  have profiles := inv.profiles c
  rcases kind with ⟨T,spec⟩|⟨p,j,U,d,privateJ,T,spec⟩
  · obtain ⟨D⟩ := twin_exists T both
    have gy := move_I (Y := Y) inv.good D T hl hr bl br spec
    have lift := stepLift_I v inv.good D T hl hr bl br spec gy
    have safe := mixedP_weak D hl hr bl br inv.safe profiles lift spec
    exact ⟨_,inv.weak c D T hl hr bl br spec gy safe⟩
  · obtain ⟨D⟩ := twin_exists T both
    have ret := c.project inv.loc
    have shapes := inv.shapes c
    have gy := marker_close (Y := Y) inv.good D T hl hr bl br privateJ.2 d spec
      inv.pureCond ret shapes profiles inv.safe (inv.ctrl.out inv.pureCond.initial ret d)
    have lift := stepLift_II c.g c.spec c.good c.cross c.seed inv.origins v inv.good
      d inv.loc D T hl hr bl br privateJ.2 spec gy
    have safe := mixedP_strong D T hl hr bl br inv.safe profiles lift privateJ.2 d.1
      (fun m => (profiles p j U d m).centre) shapes spec
    exact ⟨_,inv.strong c d D T hl hr bl br privateJ.2 spec gy safe⟩

theorem Invariant.all (inv : Invariant I X src side xi y)
    (path : Relation.ReflTransGen fullMove X Y) :
    ∃ src' : Y.coord → I.coord, Invariant I Y src' side xi y := by
  induction path with
  | refl => exact ⟨_,inv⟩
  | tail _ next ih =>
    obtain ⟨_,prior⟩ := ih
    exact prior.next c next

theorem Context.condition
    (ctrl : Control I id side xi)
    (cond : Condition Move Good (full (pureFrame I side))) :
    Condition Move Good (full I) := by
  apply (full_condition_iff I).mpr
  intro Y path
  obtain ⟨_,finalState⟩ := (invariant_initial c ctrl cond).all c path
  exact finalState.good

#print axioms Invariant.next
#print axioms Invariant.all
#print axioms Context.condition
end E949.History
