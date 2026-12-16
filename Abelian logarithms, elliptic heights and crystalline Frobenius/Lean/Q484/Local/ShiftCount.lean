import Mathlib

namespace Q484.Local

open Finset

variable {I G T : Type*} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

/-- Ordered samples with replacement failing one test on specified indices. -/
def failedShiftSamples (K : Finset I) (bad : Finset G) : Finset (I → G) :=
  univ.filter fun f => ∀ i ∈ K, f i ∈ bad

theorem failedShiftSamples_card (K : Finset I) (bad : Finset G) :
    (failedShiftSamples K bad).card ≤ bad.card ^ K.card *
      Fintype.card G ^ (Fintype.card I - K.card) := by
  let split : ↥(failedShiftSamples K bad) → (↥K → ↥bad) × (↥(Kᶜ) → G) :=
    fun f => (fun i => ⟨f.val i.val, (mem_filter.mp f.property).2 i.val i.property⟩,
      fun i => f.val i.val)
  have hinj : Function.Injective split := by
    intro f g h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ K
    · exact congrArg Subtype.val (congrFun (congrArg Prod.fst h) ⟨i, hi⟩)
    · exact congrFun (congrArg Prod.snd h) ⟨i, mem_compl.mpr hi⟩
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, card_compl]
    using Fintype.card_le_of_injective split hinj

/-- Line 918. Union over tests and choices of c failed positions. No independence
between tests is needed. The binomial factor counts positions without ordering. -/
theorem many_failed_shift_bound [DecidableEq T] (tests : Finset T) (bad : T → Finset G)
    (c b : ℕ) (hb : ∀ t ∈ tests, (bad t).card ≤ b) :
    (univ.filter (fun f : I → G => ∃ t ∈ tests,
      c ≤ (univ.filter fun i => f i ∈ bad t).card)).card ≤
      tests.card * ((Fintype.card I).choose c *
        (b ^ c * Fintype.card G ^ (Fintype.card I - c))) := by
  let choices := powersetCard c (univ : Finset I)
  have hsub : (univ.filter (fun f : I → G => ∃ t ∈ tests,
      c ≤ (univ.filter fun i => f i ∈ bad t).card)) ⊆
      tests.biUnion (fun t => choices.biUnion (fun K => failedShiftSamples K (bad t))) := by
    intro f hf
    obtain ⟨t, ht, hmany⟩ := (mem_filter.mp hf).2
    have hpos : 0 < (powersetCard c (univ.filter fun i => f i ∈ bad t)).card := by
      rw [card_powersetCard]
      exact Nat.choose_pos hmany
    obtain ⟨K, hK⟩ := card_pos.mp hpos
    obtain ⟨hk, hcard⟩ := mem_powersetCard.mp hK
    exact mem_biUnion.mpr ⟨t, ht, mem_biUnion.mpr ⟨K,
      mem_powersetCard.mpr ⟨subset_univ _, hcard⟩,
      mem_filter.mpr ⟨mem_univ _, fun i hi => (mem_filter.mp (hk hi)).2⟩⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have hs (n : ℕ) : tests.card * n = ∑ _t ∈ tests, n := by simp [sum_const]
  rw [hs]
  apply sum_le_sum
  intro t ht
  have hcount : choices.card = (Fintype.card I).choose c := by
    simp only [choices, card_powersetCard, card_univ]
  refine card_biUnion_le.trans ?_
  have hc (n : ℕ) : choices.card * n = ∑ _K ∈ choices, n := by simp [sum_const]
  rw [← hcount, hc]
  apply sum_le_sum
  intro K hk
  refine (failedShiftSamples_card K (bad t)).trans ?_
  rw [(mem_powersetCard.mp hk).2]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hb t ht) _)

end Q484.Local
