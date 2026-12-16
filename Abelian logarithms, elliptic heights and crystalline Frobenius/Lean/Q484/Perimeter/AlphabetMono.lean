import Q484.Perimeter.Scalar

namespace Q484.Perimeter.Scalar
open scoped Classical

variable {𝕜 : Type} [Field 𝕜] {S : Type} [Fintype S]

/-- An injection of alphabets gives local restrictions at all retained sites.
A single retained site recovers the common symbol in the smaller alphabet. -/
theorem diagonal_card_mono (P : OrdinarySystem 𝕜 S) (I : Set S) (hi : I.Nonempty)
    (D E : Type) [Fintype D] [Fintype E] (h : Fintype.card D ≤ Fintype.card E) :
    P.value (fun i => i ∈ I → D) (fullDiagonal I D) ≤
      P.value (fun i => i ∈ I → E) (fullDiagonal I E) := by
  obtain ⟨k,hk⟩ := hi
  let f : D → E := fun a => (Fintype.equivFin E).symm (Fin.castLE h (Fintype.equivFin D a))
  have hf : Function.Injective f := by
    intro a b he
    apply (Fintype.equivFin D).injective
    apply Fin.ext
    have hc : Fin.castLE h (Fintype.equivFin D a) = Fin.castLE h (Fintype.equivFin D b) :=
      (Fintype.equivFin E).symm.injective he
    exact congrArg (fun z : Fin (Fintype.card E) => z.val) hc
  have heq : (fun x : ∀ i, i ∈ I → D =>
      fullDiagonal (𝕜 := 𝕜) I E (fun i hi => f (x i hi))) = fullDiagonal I D := by
    funext x
    have iff_diag : (∃ b : E, ∀ i (hi : i ∈ I), f (x i hi) = b) ↔
        (∃ a : D, ∀ i (hi : i ∈ I), x i hi = a) := by
      constructor
      · rintro ⟨b,hb⟩
        exact ⟨x k hk, fun i hi => hf ((hb i hi).trans (hb k hk).symm)⟩
      · rintro ⟨a,ha⟩
        exact ⟨f a, fun i hi => congrArg f (ha i hi)⟩
    unfold fullDiagonal
    by_cases ha : ∃ a : D, ∀ i (hi : i ∈ I), x i hi = a
    · rw [ite_eq_left (iff_diag.mpr ha), ite_eq_left ha]
    · rw [ite_eq_right (mt iff_diag.mp ha), ite_eq_right ha]
  rw [← heq]
  exact P.pullback_le (D := fun i => i ∈ I → D) (E := fun i => i ∈ I → E)
    (fun _ x hi => f (x hi)) (fullDiagonal I E)

/-- Evaluation on a constant configuration yields the unit tensor. -/
theorem diagonal_one_le (P : OrdinarySystem 𝕜 S) (I : Set S) (D : Type)
    [Fintype D] [Nonempty D] :
    1 ≤ P.value (fun i => i ∈ I → D) (fullDiagonal I D) := by
  obtain ⟨a⟩ := ‹Nonempty D›
  have hp := P.pullback_le (D := fun _ => Unit) (E := fun i => i ∈ I → D)
    (fun _ _ _ => a) (fullDiagonal I D)
  have h : fullDiagonal (𝕜 := 𝕜) I D (fun _ _ => a) = 1 :=
    ite_eq_left ⟨a, fun _ _ => rfl⟩
  simpa only [h, P.unit 1 one_ne_zero] using hp

end Q484.Perimeter.Scalar

