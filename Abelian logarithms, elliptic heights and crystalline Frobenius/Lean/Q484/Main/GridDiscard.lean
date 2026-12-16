import Q484.Readout.GridComplete

open Finset Q484.Readout
open scoped Classical
namespace Q484.Main
noncomputable section

private def swapColumn {n N : ℕ} (j : Fin n) :
    FullGrid (Fin n) N ≃ FullGrid (Fin n) N :=
  let f : FullGrid (Fin n) N → FullGrid (Fin n) N :=
    fun x => (x.1, x.2.2 j, Function.update x.2.2 j x.2.1)
  have hf : Function.Involutive f := by
    intro x
    simp [f]
  ⟨f, f, hf, hf⟩

private theorem sum_grid_columns {n N : ℕ} [NeZero N] (f : Fin N → (Fin n → ZMod N) → ℕ) :
    (∑ x : FullGrid (Fin n) N, f x.1 x.2.1) =
      (∑ a, ∑ v, f a v) * Fintype.card (Fin n → Fin n → ZMod N) := by
  rw [Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro v _
  change (∑ _ : Fin n → Fin n → ZMod N, f a v) = _
  rw [sum_const, card_univ, smul_eq_mul, mul_comm]

variable {n N : ℕ} [NeZero N]

def gridLabel (x : FullGrid (Fin n) N) : Option (Fin n) → Fin n → ZMod N
  | none => x.2.1
  | some i => x.2.2 i

theorem grid_discard (bad : Fin N → Finset (Fin n → ZMod N)) (c : ℕ)
    (h : ∀ a, (bad a).card * N^2 ≤ c * Nat.card (Fin n → ZMod N)) :
    ∃ D : Finset (FullGrid (Fin n) N),
      D.card * N^2 ≤ (n+1)*c * Nat.card (FullGrid (Fin n) N) ∧
      ∀ x ∉ D, ∀ j, gridLabel x j ∉ bad x.1 := by
  let failures (j : Option (Fin n)) := univ.filter (fun x : FullGrid (Fin n) N =>
    gridLabel x j ∈ bad x.1)
  have hc (j : Option (Fin n)) : (failures j).card =
      (∑ a, (bad a).card) * Fintype.card (Fin n → Fin n → ZMod N) := by
    let f (a : Fin N) (v : Fin n → ZMod N) : ℕ := if v ∈ bad a then 1 else 0
    have eq : (failures j).card = ∑ x : FullGrid (Fin n) N, f x.1 x.2.1 := by
      cases j with
      | none =>
        unfold failures
        rw [card_filter]
        rfl
      | some j =>
        rw [← Equiv.sum_comp (swapColumn j) (fun x => f x.1 x.2.1)]
        unfold failures
        rw [card_filter]
        rfl
    have hs (a : Fin N) : (∑ v, f a v) = (bad a).card := by
      unfold f
      rw [← card_filter]
      simp
    rw [eq, sum_grid_columns f]
    simp_rw [hs]
  have bound (j : Option (Fin n)) : (failures j).card * N^2 ≤
      c * Nat.card (FullGrid (Fin n) N) := by
    have ht := sum_le_sum (s := univ) (fun a _ => h a)
    rw [← sum_mul, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at ht
    rw [hc, mul_right_comm _ _ (N^2)]
    refine (Nat.mul_le_mul_right _ ht).trans (le_of_eq ?_)
    simp only [Nat.card_eq_fintype_card, FullGrid, GridBlock, Fintype.card_prod,
      Fintype.card_fin]
    ring
  refine ⟨univ.biUnion failures,?_,?_⟩
  · refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
    rw [sum_mul]
    refine (sum_le_sum (fun j _ => bound j)).trans (le_of_eq ?_)
    rw [sum_const,card_univ,Fintype.card_option,Fintype.card_fin,smul_eq_mul,mul_assoc]
  · intro x hx j hbad
    exact hx (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,hbad⟩⟩)

end
end Q484.Main

