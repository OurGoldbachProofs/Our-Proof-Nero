import Q484.Local.ShiftCount
import Q484.Local.Blocks

namespace Q484.Local

open Finset
open scoped Classical

variable {I G T : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq T]

/-- Charge each collision to an ordered pair of indices. Removing the first
index gives an injection on that event. -/
theorem shift_collision_bound :
    (univ.filter (fun f : I → G => ¬ Function.Injective f)).card ≤
      (Fintype.card I * Fintype.card I) * Fintype.card G ^ (Fintype.card I - 1) := by
  let E := fun p : I × I => univ.filter (fun f : I → G => p.1 ≠ p.2 ∧ f p.1 = f p.2)
  have each (p : I × I) : (E p).card ≤ Fintype.card G ^ (Fintype.card I - 1) := by
    let K := (univ : Finset I).erase p.1
    let r : ↥(E p) → (↥K → G) := fun f i => f.val i.val
    have hi : Function.Injective r := by
      intro f g he
      have eq (i : I) (h : i ≠ p.1) : f.val i = g.val i :=
        congrFun he ⟨i, mem_erase.mpr ⟨h, mem_univ _⟩⟩
      apply Subtype.ext
      funext i
      by_cases h : i = p.1
      · obtain ⟨hne, hf⟩ := (mem_filter.mp f.property).2
        subst i
        exact hf.trans ((eq p.2 (Ne.symm hne)).trans
          (mem_filter.mp g.property).2.2.symm)
      · exact eq i h
    have hc : K.card = Fintype.card I - 1 := by
      rw [show K = univ.erase p.1 from rfl, card_erase_of_mem (mem_univ _), card_univ]
    simpa only [Fintype.card_fun, Fintype.card_coe, hc] using Fintype.card_le_of_injective r hi
  have hsub : univ.filter (fun f : I → G => ¬ Function.Injective f) ⊆ univ.biUnion E := by
    intro f hf
    have hn := (mem_filter.mp hf).2
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨i, j, he, hne⟩ := hn
    exact mem_biUnion.mpr ⟨(i,j), mem_univ _, mem_filter.mpr ⟨mem_univ _, hne, he⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  simpa [sum_const, Fintype.card_prod] using
    (sum_le_sum (s := (univ : Finset (I × I))) (fun p _ => each p))

/-- Lines 918–924. The incidence set contains tuples whose translated divisors
meet on some factor at some g+1 distinct indices. The geometric estimate required
for its relative size is O(|I|^(g+1)/N²). Each row test needs
b/|G| = O(N^(-min(2,ε))). -/
theorem select_shifts_and_partition (incidence : Finset (I → G))
    (tests : Finset T) (bad : T → Finset G) (c b d : ℕ)
    (hb : ∀ t ∈ tests, (bad t).card ≤ b)
    (small : incidence.card +
      (Fintype.card I * Fintype.card I) * Fintype.card G ^ (Fintype.card I - 1) +
      tests.card * ((Fintype.card I).choose c *
        (b ^ c * Fintype.card G ^ (Fintype.card I - c))) <
      Fintype.card G ^ Fintype.card I) :
    ∃ f : I → G, f ∉ incidence ∧ Function.Injective f ∧
      (∀ t ∈ tests, (univ.filter fun i => f i ∈ bad t).card < c) ∧
      ∀ U : Finset G, ∃ (R : Finset G) (blocks : Finset (Finset G)),
        R ⊆ U ∧ R.card * d < Fintype.card G ∧
        (∀ y ∈ U, y ∈ R ∨ ∃ B ∈ blocks, y ∈ B) ∧
        (∀ B ∈ blocks, B ⊆ U ∧ Disjoint B R ∧ Fintype.card I ≤ B.card * d ∧
          B.card ≤ Fintype.card I ∧ ∃ x : G, ∀ y ∈ B, ∃ i : I, x + f i = y) ∧
        (∀ B ∈ blocks, ∀ C ∈ blocks, B ≠ C → Disjoint B C) := by
  let collisions := univ.filter (fun f : I → G => ¬ Function.Injective f)
  let failures := univ.filter (fun f : I → G => ∃ t ∈ tests,
      c ≤ (univ.filter fun i => f i ∈ bad t).card)
  have hlt : ((incidence ∪ collisions) ∪ failures).card < (univ : Finset (I → G)).card := by
    rw [card_univ, Fintype.card_fun]
    exact lt_of_le_of_lt ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add le_rfl
        (shift_collision_bound (I := I) (G := G))))
        (many_failed_shift_bound (I := I) tests bad c b hb))) small
  obtain ⟨f, hf⟩ : ∃ f : I → G, f ∉ (incidence ∪ collisions) ∪ failures := by
    by_contra! h
    exact (not_le_of_gt hlt) (card_le_card (fun f _ => h f))
  have hinc : f ∉ incidence := fun h => hf (mem_union.mpr (.inl (mem_union.mpr (.inl h))))
  have hinj : Function.Injective f := by
    by_contra h
    exact hf (mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _, h⟩)))))
  refine ⟨f, hinc, hinj, ?_, ?_⟩
  · intro t ht
    by_contra! h
    exact hf (mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _, t, ht, h⟩)))
  · intro U
    have hcard : (univ.image f).card = Fintype.card I := by
      rw [card_image_of_injective _ hinj, card_univ]
    obtain ⟨R, blocks, hr, hs, hu, hblock, hp⟩ :=
      greedy_translate_partition (univ.image f) (univ_nonempty.image f) d U
    refine ⟨R, blocks, hr, hs, hu, ?_, hp⟩
    intro B hB
    obtain ⟨hsub, hd, hlo, hhi, x, hx⟩ := hblock B hB
    rw [hcard] at hlo hhi
    refine ⟨hsub, hd, hlo, hhi, x, ?_⟩
    intro y hy
    obtain ⟨a, ha, he⟩ := hx y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact ⟨i, he⟩

end Q484.Local
