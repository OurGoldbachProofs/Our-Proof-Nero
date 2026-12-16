import Q484.Main.GridSelection
import Q484.Local.ReceivingShiftCount

namespace Q484.PositiveSection
open Finset Q484.Division Q484.Main Q484.Local Q484.Readout
open scoped Classical Fin.CommRing

theorem zeroCountUnion {R T : Type} [Fintype R] [Fintype T] {q : ℕ}
    (good : R → T → Prop)
    (h : ∀ r, (univ.filter fun a => ¬ good r a).card * q ≤ Fintype.card T) :
    (univ.filter fun a => ¬ ∀ r, good r a).card * q ≤ Fintype.card T * Fintype.card R := by
  let bad := fun r => univ.filter fun a => ¬ good r a
  have sub : (univ.filter fun a => ¬ ∀ r, good r a) ⊆ univ.biUnion bad := by
    intro a ha
    obtain ⟨r, hr⟩ := not_forall.mp (mem_filter.mp ha).2
    exact mem_biUnion.mpr ⟨r, mem_univ _, mem_filter.mpr ⟨mem_univ _, hr⟩⟩
  refine (Nat.mul_le_mul_right q ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum (fun r _ => h r)).trans (le_of_eq ?_)
  rw [sum_const, card_univ, smul_eq_mul, mul_comm]

theorem zeroCountScale {R T : Type} [Fintype R] [Fintype T] {q q' : ℕ}
    (good : R → T → Prop)
    (h : ∀ r, (univ.filter fun a => ¬ good r a).card * q ≤ Fintype.card T)
    (hq : q' * Fintype.card R ≤ q) :
    (univ.filter fun a => ¬ ∀ r, good r a).card * q' ≤ Fintype.card T := by
  cases isEmpty_or_nonempty R with
  | inl hR =>
    letI := hR
    simp
  | inr hR =>
    letI := hR
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := R))
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ hq).trans (zeroCountUnion good h)

theorem zeroCountIndependent {R T : Type} [Fintype R] [Fintype T] [AddCommGroup T]
    {q : ℕ} (good : R → T → Prop)
    (h : ∀ r, (univ.filter fun a => ¬ good r a).card * q ≤ Fintype.card T) :
    (univ.filter fun a : R → T => ¬ ∀ r, good r (a r)).card * q ≤
      Fintype.card (R → T) * Fintype.card R := by
  let bad := fun r => univ.filter fun a => ¬ good r a
  have count (r : R) : (bad r).card * q ≤ 1 * Nat.card T := by
    rw [one_mul, Nat.card_eq_fintype_card]
    exact h r
  rw [mul_comm (Fintype.card (R → T))]
  simpa only [mul_one, Nat.card_eq_fintype_card] using coordinateBadCount
    (univ.filter fun a : R → T => ¬ ∀ r, good r (a r)) bad count (by
      intro a ha
      obtain ⟨r, hr⟩ := not_forall.mp (mem_filter.mp ha).2
      exact ⟨r, mem_filter.mpr ⟨mem_univ _, hr⟩⟩)

theorem zeroCountGrid {R : Type} [Fintype R] {n N q q' : ℕ} [NeZero N]
    (good : FullGrid (Fin n) N → Prop)
    (h : ∀ x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      ¬ good (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
        Fintype.card (Option (Fin n) → Fin n → ZMod N))
    (hq : q' * Fintype.card R ≤ q) (x : R → FullGrid (Fin n) N) :
    (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      ¬ ∀ r, good (x r + gridTorsionEmbed (Fin n) N a)).card * q' ≤
        Fintype.card (Option (Fin n) → Fin n → ZMod N) :=
  zeroCountScale (fun r a => good (x r + gridTorsionEmbed (Fin n) N a))
    (fun r => h (x r)) hq

end Q484.PositiveSection

