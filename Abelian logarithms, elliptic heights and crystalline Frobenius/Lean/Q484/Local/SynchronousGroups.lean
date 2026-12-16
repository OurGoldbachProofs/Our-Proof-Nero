import Q484.Local.GroupedExceptions
import Q484.Local.GreedySize
import Q484.Local.GridBlocks

namespace Q484.Local
open Finset
open scoped Classical

variable {I L M : Type} [AddCommGroup I] [DecidableEq I]

private theorem groupBad {G : Type} {t : G → ℕ} (S : Finset I)
    (e : I ≃ Σ g, Fin (t g))
    (repr : ∀ g, ∃ (x : I) (emb : Fin (t g) ↪ ↥S), ∀ i,
      x + (emb i).val = e.symm ⟨g,i⟩)
    (c : ℕ) (bad : L → Finset I)
    (hf : ∀ l x, (S.filter fun y => x + y ∈ bad l).card ≤ c) :
    ∃ B : ∀ g, L → Finset (Fin (t g)), (∀ g l, (B g l).card ≤ c) ∧
      (∀ g l, bad l = ∅ → B g l = ∅) ∧
      ∀ g l i, i ∈ B g l ↔ e.symm ⟨g,i⟩ ∈ bad l := by
  obtain ⟨B, hb, he⟩ := groupedExceptions S e repr (fun l i => i ∉ bad l) c
    (by intro l x; simpa using hf l x)
  refine ⟨fun g l => (B g l).filter fun i => e.symm ⟨g,i⟩ ∈ bad l,
    fun g l => (card_filter_le _ _).trans (hb g l), ?_, ?_⟩
  · intro g l hl
    simp [hl]
  · intro g l i
    rw [mem_filter]
    exact ⟨And.right, fun h => ⟨Classical.byContradiction fun hn => he g l i hn h, h⟩⟩

theorem synchronousGroups [Fintype I] [Nonempty I] (S : Finset I) (hS : S.Nonempty)
    (n c : ℕ) (hn : n ^ 2 ≤ S.card) (bad : L → Finset I) (bad' : M → Finset I)
    (hf : ∀ l x, (S.filter fun y => x + y ∈ bad l).card ≤ c)
    (ha : ∀ l x, (S.filter fun y => x + y ∈ bad' l).card ≤ c) :
    ∃ (R : Finset I) (blocks : Finset (Finset I))
      (e : I ≃ Σ g : ↥blocks ⊕ ↥R, Fin (greedyWidth R blocks g)),
      R.card * n < Fintype.card I ∧
      (blocks.card + R.card) * n ≤ 2 * Fintype.card I ∧
      (∀ g, greedyWidth R blocks g ≤ S.card) ∧
      ∃ (B : ∀ g, L → Finset (Fin (greedyWidth R blocks g)))
        (C : ∀ g, M → Finset (Fin (greedyWidth R blocks g))),
        (∀ g l, (B g l).card ≤ c) ∧ (∀ g l, (C g l).card ≤ c) ∧
        (∀ g l, bad l = ∅ → B g l = ∅) ∧
        (∀ g l i, i ∈ B g l ↔ e.symm ⟨g,i⟩ ∈ bad l) ∧
        (∀ g l i, i ∈ C g l ↔ e.symm ⟨g,i⟩ ∈ bad' l) := by
  obtain ⟨R, blocks, e, hr, hl, hmax, repr⟩ := greedyIndexAll S hS n
  obtain ⟨B, hb, hs, he⟩ := groupBad S e repr c bad hf
  obtain ⟨C, hc, _, he'⟩ := groupBad S e repr c bad' ha
  exact ⟨R, blocks, e, hr, greedy_size R blocks e S.card n hn hr hl, hmax,
    B, C, hb, hc, hs, he, he'⟩

theorem synchronousGrid {G D F W : Type} [DecidableEq G] [Zero F] {t : G → ℕ}
    (e : I ≃ Σ g, Fin (t g)) (raw : W → Matrix (I × D) (I × D) F)
    (h : ∀ u (i j : I × D), i.1 ≠ j.1 → raw u i j = 0) :
    (fun u => sumGrid (gridBlockIndex e D) (gridBlockRestrict e (raw u))) = raw := by
  funext u
  exact (gridBlocks e (raw u) (h u)).symm

theorem synchronousRankBudget [Fintype I] (R : Finset I) (blocks : Finset (Finset I))
    (D : Type) [Fintype D] (n c : ℕ)
    (hr : R.card * n < Fintype.card I)
    (hs : (blocks.card + R.card) * n ≤ 2 * Fintype.card I) :
    ((∑ _g : ↥blocks ⊕ ↥R, c * Fintype.card D) + R.card * Fintype.card D) * n ≤
      Fintype.card (I × D) * (2 * c + 1) := by
  simp only [sum_const, card_univ, Fintype.card_sum, Fintype.card_coe, smul_eq_mul,
    Fintype.card_prod]
  calc
    _ = ((blocks.card + R.card) * n) * (c * Fintype.card D) +
        (R.card * n) * Fintype.card D := by ring
    _ ≤ (2 * Fintype.card I) * (c * Fintype.card D) +
        Fintype.card I * Fintype.card D :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hs) (Nat.mul_le_mul_right _ hr.le)
    _ = _ := by ring

end Q484.Local
