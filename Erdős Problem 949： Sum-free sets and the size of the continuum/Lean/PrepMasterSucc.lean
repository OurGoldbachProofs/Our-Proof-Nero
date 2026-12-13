import PrepMasterLevel
import CHClosureFamily
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Prep.Level
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

instance : NoMaxOrder (Level M) where
  exists_gt x := by
    by_contra! hn
    have spec := succCardM_spec (omegaM_isCardinal (M := M))
    have eq : CardEqM (pairM x.val x.val) (succCardM (omegaM M)) := by
      apply cofinal_succCardM_cardEq ⟨omegaM_isCardinal,subM_refl _⟩
      · intro y hy
        rcases mem_pairM.mp hy with rfl|rfl <;> exact x.property
      · intro y hy
        exact ⟨x.val,mem_pairM.mpr (Or.inl rfl),hn (⟨y,hy⟩ : Level M)⟩
    exact not_cardLeM_of_ord_lt spec.1 spec.2.2.1
      (cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm eq)) (CH.countable_singleton x.val))

theorem next_mem (x : Level M) : succOrdM x.val ∈ₘ succCardM (omegaM M) := by
  obtain ⟨y,hy⟩ := exists_gt x
  have h := ord_succ_le_of_lt x.ord y.ord ((lt_iff x y).mp hy)
  rcases (ord_sub_iff (isOrdinalM_succ x.ord) y.ord).mp h with hlt|he
  · exact ord_mem_trans (succCardM_spec omegaM_isCardinal).1.1 hlt y.property
  · rw [he]; exact y.property

noncomputable instance : SuccOrder (Level M) :=
  SuccOrder.ofSuccLeIff (fun x => ⟨succOrdM x.val,next_mem x⟩) (by
    intro x y
    exact ⟨fun h => h x.val (mem_succOrdM.mpr (.inl rfl)),ord_succ_le_of_lt x.ord y.ord⟩)

#print axioms next_mem
end E949.Prep.Level
