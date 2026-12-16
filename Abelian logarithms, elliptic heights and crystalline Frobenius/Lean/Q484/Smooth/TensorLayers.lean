import Q484.Smooth.JetLayers

namespace Q484.Smooth
open Finset
noncomputable section
open scoped Classical

private def tensorBadAt {R : Type*} [Fintype R] (d J T : ℕ) (r : R) :
    Finset (R → JetIndex d J) :=
  univ.filter fun a => J ≤ jetDegree (a r).val + T

def tensorBad (R : Type*) [Fintype R] (d J T : ℕ) : Finset (R → JetIndex d J) :=
  univ.biUnion (tensorBadAt (R := R) d J T)

theorem tensorBad_compl {R : Type*} [Fintype R] {d J T : ℕ}
    {a : R → JetIndex d J} (ha : a ∉ tensorBad R d J T) (r : R) :
    jetDegree (a r).val + T < J := by
  by_contra! h
  exact ha (mem_biUnion.mpr ⟨r, mem_univ _, mem_filter.mpr ⟨mem_univ _, h⟩⟩)

private theorem tensorBadAt_card {R : Type*} [Fintype R] (d J T : ℕ)
    (hd : 0 < d) (r : R) :
    J * (tensorBadAt d J T r).card ≤ d * T * Fintype.card (R → JetIndex d J) := by
  by_cases hn : (tensorBadAt d J T r).Nonempty
  · obtain ⟨a, _⟩ := hn
    have hp : 0 < Fintype.card (JetIndex d J) := Fintype.card_pos_iff.mpr ⟨a r⟩
    let s := jetIndices d J \ jetIndices d (J-T)
    let f : (R → JetIndex d J) × JetIndex d J → (R → JetIndex d J) × (Fin d → ℕ) :=
      fun x => (Function.update x.1 r x.2, (x.1 r).val)
    have hf : Function.Injective f := by
      rintro ⟨u, i⟩ ⟨v, j⟩ h
      have h₁ : Function.update u r i = Function.update v r j := congrArg Prod.fst h
      have h₂ : u r = v r := Subtype.ext (congrArg Prod.snd h)
      apply Prod.ext
      · change u = v
        funext t
        by_cases ht : t = r
        · exact ht.symm ▸ h₂
        · simpa [ht] using congrFun h₁ t
      · simpa using congrFun h₁ r
    have hc : ((tensorBadAt d J T r) ×ˢ (univ : Finset (JetIndex d J))).card ≤
        ((univ : Finset (R → JetIndex d J)) ×ˢ s).card := by
      refine card_le_card_of_injOn f ?_ hf.injOn
      intro x hx
      have hb := (mem_filter.mp (mem_product.mp hx).1).2
      refine mem_product.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨?_, ?_⟩⟩
      · exact (mem_jetIndices _ _ _).mpr (x.1 r).property
      · change (x.1 r).val ∉ jetIndices d (J-T)
        rw [mem_jetIndices]
        unfold jetDegree at hb
        omega
    rw [card_product, card_product, card_univ, card_univ] at hc
    have ht : J * s.card ≤ d * T * Fintype.card (JetIndex d J) := by
      rw [← jetIndices_card_eq]
      exact jet_terminal_ratio d J T hd
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ = J * ((tensorBadAt d J T r).card * Fintype.card (JetIndex d J)) := by ring
      _ ≤ J * (Fintype.card (R → JetIndex d J) * s.card) := Nat.mul_le_mul_left _ hc
      _ = Fintype.card (R → JetIndex d J) * (J * s.card) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left (Fintype.card (R → JetIndex d J)) ht).trans_eq (by ring)
  · simp [not_nonempty_iff_eq_empty.mp hn]

theorem tensorBad_card (R : Type*) [Fintype R] (d J T : ℕ) (hd : 0 < d) :
    J * (tensorBad R d J T).card ≤
      Fintype.card R * d * T * Fintype.card (R → JetIndex d J) := by
  calc
    _ ≤ J * ∑ r : R, (tensorBadAt d J T r).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ r : R, J * (tensorBadAt d J T r).card := mul_sum _ _ _
    _ ≤ ∑ _r : R, d * T * Fintype.card (R → JetIndex d J) :=
      sum_le_sum fun r _ => tensorBadAt_card d J T hd r
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]; ring

end
end Q484.Smooth
