import Q484.Smooth.WordLocal

namespace Q484.Criterion
open Q484.Smooth
open scoped Classical

abbrev BoundedLetter (k m : ℕ) :=
  {l : (Fin k → ℤ) ⊕ Finset (Fin k) // boundedLetter m l}

abbrev BoundedAlphabet (I : Type) (k m : ℕ) := I × BoundedLetter k m

variable {k m : ℕ}

private def encodeBounded : BoundedLetter k m →
    (Fin k → ↥(Finset.Icc (-(m:ℤ)) (m:ℤ))) ⊕ Finset (Fin k)
  | ⟨.inl v,h⟩ => .inl fun i => ⟨v i, Finset.mem_Icc.mpr (by
      have hi : (v i).natAbs ≤ m := h i
      omega)⟩
  | ⟨.inr s,_⟩ => .inr s

private def decodeBounded :
    (Fin k → ↥(Finset.Icc (-(m:ℤ)) (m:ℤ))) ⊕ Finset (Fin k) →
      (Fin k → ℤ) ⊕ Finset (Fin k)
  | .inl v => .inl (fun i => (v i).val)
  | .inr s => .inr s

instance boundedLetterFinite : Finite (BoundedLetter k m) := by
  apply Finite.of_injective encodeBounded
  have h (x : BoundedLetter k m) : decodeBounded (encodeBounded x) = x.val := by
    rcases x with ⟨v|s,hx⟩ <;> rfl
  intro x y he
  apply Subtype.ext
  rw [← h x, ← h y, he]

noncomputable def boundedAlphabetFintype (I : Type) [Fintype I] (k m : ℕ) :
    Fintype (BoundedAlphabet I k m) := Fintype.ofFinite _

noncomputable def boundedDigits (d : Fin k → ℤ)
    (hd : ∀ j i, (digitFactor m (d j) j i).natAbs ≤ m) : List (BoundedLetter k m) :=
  (digitLetters m d).attach.map (fun l => ⟨l.val, digitLetters_bounded d hd l.val l.property⟩)

theorem boundedDigits_map {α : Type} (d : Fin k → ℤ)
    (hd : ∀ j i, (digitFactor m (d j) j i).natAbs ≤ m)
    (f : ((Fin k → ℤ) ⊕ Finset (Fin k)) → α) :
    (boundedDigits d hd).map (fun l => f l.val) = (digitLetters m d).map f := by
  unfold boundedDigits
  rw [List.map_map]
  change List.map (fun a => f a.val) (digitLetters m d).attach = _
  rw [List.attach_map_val]

end Q484.Criterion
