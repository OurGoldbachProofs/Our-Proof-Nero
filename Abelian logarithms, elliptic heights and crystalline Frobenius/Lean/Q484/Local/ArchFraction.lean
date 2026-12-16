import Q484.Local.ReceivingShiftCount
import Q484.Tubes.Rows

namespace Q484.Local
open Q484.Division Q484.Readout Q484.Tubes Finset
open scoped Classical Fin.CommRing

variable {n N k q d : ℕ} [NeZero N]

def archGridGood (good : Fin N → (Fin n → ZMod N) → Prop)
    (x : Fin k → FullGrid (Fin n) N) : Prop :=
  ∀ i, good (x i).1 (x i).2.1 ∧ ∀ l, good 0 ((x i).2.2 l)

theorem archFraction (hk : 0 < k)
    (good : Fin N → (Fin n → ZMod N) → Prop)
    (bad : Fin N → Finset (Fin n → ZMod N))
    (keep : ∀ t y, y ∉ bad t → good t y)
    (bound : ∀ t, (bad t).card * (q * (k * (n+1))) ≤ Nat.card (Fin n → ZMod N))
    (x : Fin k → FullGrid (Fin n) N) :
    (univ.filter fun a : Fin k × Option (Fin n) → Fin n → ZMod N =>
      ¬ archGridGood good (x + orderedTorsionEmbed (Fin n) N k a)).card * q ≤
        Fintype.card (Fin k × Option (Fin n) → Fin n → ZMod N) := by
  let sets : Fin k × Option (Fin n) → Finset (Fin n → ZMod N) := fun j =>
    match j.2 with
    | none => (bad (x j.1).1).image (fun y => y - (x j.1).2.1)
    | some l => (bad 0).image (fun y => y - (x j.1).2.2 l)
  have hcount (j : Fin k × Option (Fin n)) :
      (sets j).card * (q * (k * (n+1))) ≤ 1 * Nat.card (Fin n → ZMod N) := by
    rw [one_mul]
    rcases j with ⟨i, _ | l⟩
    · exact (Nat.mul_le_mul_right _ card_image_le).trans (bound (x i).1)
    · exact (Nat.mul_le_mul_right _ card_image_le).trans (bound 0)
  have h := coordinateBadCount
    (univ.filter fun a : Fin k × Option (Fin n) → Fin n → ZMod N =>
      ¬ archGridGood good (x + orderedTorsionEmbed (Fin n) N k a))
    sets hcount (by
      intro a ha
      by_contra! hn
      apply (mem_filter.mp ha).2
      intro i
      constructor
      · change good ((x i).1 + 0) ((x i).2.1 + a (i,none))
        rw [add_zero]
        apply keep
        intro hm
        apply hn (i,none)
        exact mem_image.mpr ⟨_,hm,add_sub_cancel_left _ _⟩
      · intro l
        change good 0 ((x i).2.2 l + a (i,some l))
        apply keep
        intro hm
        apply hn (i,some l)
        exact mem_image.mpr ⟨_,hm,add_sub_cancel_left _ _⟩)
  rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_fin,
    mul_one, Nat.card_eq_fintype_card, ← mul_assoc, mul_comm (k * (n+1))] at h
  exact Nat.le_of_mul_le_mul_right h (by positivity)

theorem archPolarFraction (hk : 0 < k)
    (grid : Fin N → ((Fin n → ZMod N) ≃ (Fin d → Fin N)))
    (f : (Fin d → ℝ) → ℝ) (b : Fin d → ℝ) (a : Fin N → ℝ) (eps : ℝ)
    (C R B : ℝ) (hC : 0 ≤ C) (hR : 0 < R)
    (budget : C * (R ^ B)⁻¹ * (q * (k * (n+1)) : ℕ) ≤ 1)
    (bound : ∀ t, (polarRows (grid t) f b (a t) eps).card ≤
      ⌊C * (R ^ B)⁻¹ * (N : ℝ)^d⌋₊)
    (x : Fin k → FullGrid (Fin n) N) :
    (univ.filter fun z : Fin k × Option (Fin n) → Fin n → ZMod N =>
      ¬ archGridGood (fun t y => y ∉ polarRows (grid t) f b (a t) eps)
        (x + orderedTorsionEmbed (Fin n) N k z)).card * q ≤
        Fintype.card (Fin k × Option (Fin n) → Fin n → ZMod N) := by
  refine archFraction hk _ (fun t => polarRows (grid t) f b (a t) eps)
    (fun _ _ h => h) ?_ x
  intro t
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (grid t), Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]
  have h : ((polarRows (grid t) f b (a t) eps).card : ℝ) ≤ C * (R ^ B)⁻¹ * (N : ℝ)^d :=
    (Nat.cast_le.mpr (bound t)).trans (Nat.floor_le (by positivity))
  have hh := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (q * (k * (n+1))))
  rw [mul_right_comm (C * (R ^ B)⁻¹)] at hh
  have hh' := hh.trans (mul_le_mul_of_nonneg_right budget (pow_nonneg (Nat.cast_nonneg N) d))
  rw [one_mul] at hh'
  exact_mod_cast hh'

theorem archRelabelFraction {H : Type} [Fintype H] (hk : 0 < k)
    (grid : Fin N → ((Fin n → ZMod N) ≃ H))
    (bad : Fin N → Finset H)
    (bound : ∀ t, (bad t).card * (q * (k * (n+1))) ≤ Nat.card H)
    (x : Fin k → FullGrid (Fin n) N) :
    (univ.filter fun z : Fin k × Option (Fin n) → Fin n → ZMod N =>
      ¬ archGridGood (fun t y => grid t y ∉ bad t)
        (x + orderedTorsionEmbed (Fin n) N k z)).card * q ≤
        Fintype.card (Fin k × Option (Fin n) → Fin n → ZMod N) := by
  refine archFraction hk _ (fun t => (bad t).map (grid t).symm.toEmbedding) ?_ ?_ x
  · intro t y hy hm
    exact hy (mem_map.mpr ⟨grid t y, hm, (grid t).symm_apply_apply y⟩)
  · intro t
    rw [card_map, Nat.card_congr (grid t)]
    exact bound t

end Q484.Local
