import GapsBase

open Finset
namespace Gaps.Sieve
variable {K p : ℕ}

theorem allowed_modulus (hp : 0 < p) (H : Fin K → ℕ) :
    ((range p).filter (fun b => ∀ i, ¬ p ∣ b + H i)).card +
      ((univ.image H).image (· % p)).card = p := by
  letI : NeZero p := ⟨hp.ne'⟩
  have bad : ((range p).filter (fun b => ¬ ∀ i, ¬ p ∣ b + H i)).card =
      ((univ.image H).image (· % p)).card := by
    refine card_bij (fun b _ => (-(b : ZMod p)).val) ?_ ?_ ?_
    · intro b hb
      have h := (mem_filter.mp hb).2
      push Not at h
      obtain ⟨i,hi⟩ := h
      refine mem_image.mpr ⟨H i, mem_image_of_mem H (mem_univ i), ?_⟩
      have he : -(b : ZMod p) = H i := by
        rw [neg_eq_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
        exact hi
      rw [he, ZMod.val_natCast]
    · intro a ha b hb eq
      have e := neg_injective ((ZMod.val_injective p) eq)
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp ha).1),
        ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hb).1)] using congrArg ZMod.val e
    · intro b hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      refine ⟨(-(H i : ZMod p)).val, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ?_⟩, ?_⟩
      · intro h
        apply h i
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val, neg_add_cancel]
      · rw [ZMod.natCast_zmod_val, neg_neg, ZMod.val_natCast]
  rw [← bad, card_filter_add_card_filter_not, card_range]

theorem allowed_prime (hp : Nat.Prime p) (H : Fin K → ℕ) :
    ((range p).filter (fun b => ∀ i, ¬ p ∣ b + H i)).card +
      ((univ.image H).image (· % p)).card = p := allowed_modulus hp.pos H

theorem adm_lt (hp : Nat.Prime p) {H : Fin K → ℕ} (ha : Gaps.Admissible H) :
    ((univ.image H).image (· % p)).card < p := by
  obtain ⟨b,hb⟩ := ha p hp
  have pos : 0 < ((range p).filter (fun a => ∀ i, ¬ p ∣ a + H i)).card := by
    refine card_pos.mpr ⟨b % p,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),?_⟩⟩
    intro i hi
    apply hb i
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_mod] at hi
    rwa [← ZMod.natCast_eq_zero_iff, Nat.cast_add]
  have h := allowed_prime hp H
  omega

#print axioms allowed_prime
#print axioms adm_lt
end Gaps.Sieve
