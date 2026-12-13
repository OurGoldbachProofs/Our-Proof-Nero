import EncReachTransport
import HistoryFull
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

/-- The code need not be unique. Every legal step admits transport in both directions. -/
theorem transport_guarded (wf : WellFounded (L_ZFC.Mem (M := M))) {U : M}
    {edge : M → M → Prop} {good : M → Prop}
    {X : Type*} {move : X → X → Prop} {valid : X → Prop}
    (rep : M → X → Prop)
    (checks : ∀ a x, a ∈ₘ U → rep a x → (good a ↔ valid x))
    (forward : ∀ a x, a ∈ₘ U → rep a x → valid x → ∀ b, b ∈ₘ U → edge a b →
      ∃ y, move x y ∧ rep b y)
    (back : ∀ a x, a ∈ₘ U → rep a x → valid x → ∀ y, move x y →
      ∃ b, b ∈ₘ U ∧ edge a b ∧ rep b y)
    {a : M} {x : X} (ha : a ∈ₘ U) (hx : rep a x) :
    Condition U edge good a ↔ E949.Restriction.Condition move valid x := by
  rw [condition_iff wf ha]
  constructor
  · intro h y path
    have witness : ∃ b, b ∈ₘ U ∧ rep b y ∧
        Relation.ReflTransGen (fun p q => p ∈ₘ U ∧ q ∈ₘ U ∧ edge p q) a b := by
      induction path with
      | refl => exact ⟨a,ha,hx,.refl⟩
      | tail _ step ih =>
        obtain ⟨p,hp,hr,hpath⟩ := ih
        obtain ⟨q,hq,he,hs⟩ := back _ _ hp hr ((checks _ _ hp hr).mp (h _ hpath)) _ step
        exact ⟨q,hq,hs,hpath.tail ⟨hp,hq,he⟩⟩
    obtain ⟨b,hb,hr,hp⟩ := witness
    exact (checks b y hb hr).mp (h b hp)
  · intro h b path
    have witness : b ∈ₘ U ∧ ∃ y, rep b y ∧ Relation.ReflTransGen move x y := by
      induction path with
      | refl => exact ⟨ha,x,hx,.refl⟩
      | tail _ step ih =>
        obtain ⟨hp,y,hr,hpath⟩ := ih
        obtain ⟨z,hmove,hs⟩ := forward _ _ hp hr (h hpath) _ step.2.1 step.2.2
        exact ⟨step.2.1,z,hs,hpath.tail hmove⟩
    obtain ⟨hb,y,hr,hp⟩ := witness
    exact (checks b y hb hr).mpr (h hp)
#print axioms transport_guarded

open E949.Restriction.Padding E949.History

theorem frame_condition_iff {α : Type} [LinearOrder α] [OrderBot α]
    (wf : WellFounded (L_ZFC.Mem (M := M))) {U : M}
    {edge : M → M → Prop} {good : M → Prop}
    (rep : M → Frame α → Prop)
    (checks : ∀ a x, a ∈ₘ U → rep a x → (good a ↔ fullGood x))
    (forward : ∀ a x, a ∈ₘ U → rep a x → fullGood x → ∀ b, b ∈ₘ U → edge a b →
      ∃ y, fullMove x y ∧ rep b y)
    (back : ∀ a x, a ∈ₘ U → rep a x → fullGood x → ∀ y, fullMove x y →
      ∃ b, b ∈ₘ U ∧ edge a b ∧ rep b y)
    {a : M} {x : Frame α} (ha : a ∈ₘ U) (hx : rep a x) :
    Condition U edge good a ↔ E949.Restriction.Condition Move Good (full x) :=
  (transport_guarded wf rep checks forward back ha hx).trans (full_condition_iff x).symm

#print axioms frame_condition_iff
end E949.Enc
