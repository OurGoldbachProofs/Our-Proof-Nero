import Q484.Spectral.Incidence
import Q484.Spectral.MiddleFactor

namespace Q484.Spectral
open scoped Classical

variable {s d : ℕ} {C H : Type}

def previousSite (s : ℕ) (horizontal : Bool) (k : Fin (s+1)) : ExtendedSites s :=
  if h : k.val < s then
    if horizontal then .inr (⟨k.val,h⟩ : Fin s).rev else .inl (.inr (⟨k.val,h⟩ : Fin s).rev)
  else .inl (.inl 0)

theorem previousLast (b : Bool) :
    previousSite s b (Fin.last s) = .inl (.inl 0) := by
  unfold previousSite
  exact dite_eq_right (show ¬ (Fin.last s).val < s from lt_irrefl _)

theorem previousCast (b : Bool) (k : Fin s) :
    previousSite s b k.castSucc =
      if b then .inr k.rev else .inl (.inr k.rev) := by
  unfold previousSite
  exact dite_eq_left (show k.castSucc.val < s from k.isLt)

def bitRead (x : Fin 2) : Bool := decide (x = 1)

def stepSite (j : Fin s) : Bool × Bool → ExtendedSites s
  | (false,false) => previousSite s true j.succ
  | (false,true) => previousSite s false j.succ
  | (true,false) => .inl (.inr j.rev)
  | (true,true) => .inr j.rev

theorem stepReads (j : Fin s) :
    ∃ leg : ∀ i, transferInput s d C H (stepSite j i) → correctionTarget C H i,
      ∀ z : ∀ i, transferInput s d C H i, (fun i => leg i (z (stepSite j i))) = stepInputs j z := by
  have hu (k : Fin (s+1)) :
      ∃ f : transferInput s d C H (previousSite s true k) → C,
        ∀ z : ∀ i, transferInput s d C H i, f (z (previousSite s true k)) =
          ((pathSplit s C H).symm (fun i => (z i).2.2) k).1 := by
    cases k using Fin.lastCases with
    | last =>
      rw [previousLast]
      simp only [pathInitial]
      exact ⟨fun x => x.2.2.1, fun _ => rfl⟩
    | cast k =>
      rw [previousCast]
      simp only [ite_true, pathRead]
      exact ⟨fun x => x.2.2, fun _ => rfl⟩
  have hv (k : Fin (s+1)) :
      ∃ f : transferInput s d C H (previousSite s false k) → H,
        ∀ z : ∀ i, transferInput s d C H i, f (z (previousSite s false k)) =
          ((pathSplit s C H).symm (fun i => (z i).2.2) k).2 := by
    cases k using Fin.lastCases with
    | last =>
      rw [previousLast]
      simp only [pathInitial]
      exact ⟨fun x => x.2.2.2, fun _ => rfl⟩
    | cast k =>
      rw [previousCast]
      simp only [Bool.false_eq_true, ite_false, pathRead]
      exact ⟨fun x => x.2.2, fun _ => rfl⟩
  obtain ⟨u, h⟩ := hu j.succ
  obtain ⟨v, g⟩ := hv j.succ
  let leg : ∀ i, transferInput s d C H (stepSite j i) → correctionTarget C H i
    | (false,false) => u
    | (false,true) => v
    | (true,false) => fun x => (bitRead x.2.1, x.1)
    | (true,true) => fun x => x.1
  refine ⟨leg, fun z => ?_⟩
  funext i
  rcases i with ⟨b,c⟩
  cases b <;> cases c
  · exact h z
  · exact g z
  · rfl
  · rfl

end Q484.Spectral
