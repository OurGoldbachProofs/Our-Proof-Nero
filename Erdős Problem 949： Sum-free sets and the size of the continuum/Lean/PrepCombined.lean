import PrepTowerSplit
import PrepJointCC
import PrepLayerAssoc
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.PrepTower
open E949.Layer E949.Prep
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

variable {F i : M}
theorem Tower.joint_split (t : Tower F) (D : M) (P : ForcingPoset M) (ccP : IsKappaCCM P (F ⬝ₘ i)) (hi : i ∈ₘ index M) :
    SplitAt (prodPoset P (slicePoset D (seq_regular F))) (F ⬝ₘ i) := by
  let B := sepM (index M) (Def1.const_mem i)
  have subA : succOrdM i ⊆ₘ index M := ord_succ_le_of_lt (isOrdinalM_mem indexOrd hi) indexOrd hi
  have ra : regularOn (θseq F) (succOrdM i) := fun j hj => seq_regular F j (subA _ hj)
  have rb : regularOn (θseq F) B := fun j hj => seq_regular F j ((mem_sepM _).mp hj).1
  have eq : succOrdM i ∪ₘ B = index M := by
    apply extM
    intro j
    rw [mem_unionM,mem_succOrdM,mem_sepM]
    constructor
    · rintro ((rfl|h)|h)
      · exact hi
      · exact indexOrd.1 _ hi _ h
      · exact h.1
    · intro hj
      rcases ord_trichotomy (isOrdinalM_mem indexOrd hj) (isOrdinalM_mem indexOrd hi) with h|h|h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨hj,h⟩
  have dis : ∀ j, j ∈ₘ succOrdM i → ¬ j ∈ₘ B := by
    intro j hj hb
    have h : i ∈ₘ j := ((mem_sepM _).mp hb).2
    rcases mem_succOrdM.mp hj with rfl|h'
    · exact mem_irreflM _ h
    · exact mem_irreflM _ ((isOrdinalM_mem indexOrd hi).1 _ h' _ h)
  have reg : IsRegularCardM (F ⬝ₘ i) := by rw [t.step _ hi]; exact mu_reg _
  obtain ⟨e⟩ := split_transport D (seq_regular F) ra rb eq dis
  refine ⟨reg,_,_,⟨mul_iso P e⟩,?_,?_⟩
  · have h := (seq_regular F _ hi).1
    have big : index M ⊆ₘ (θseq F ⬝ₘ i) := by
      rw [seq_app _ hi]
      exact succ_sub omegaM_isCardinal (thetaCard _) (omega_lt_theta _)
    have hl := cardM_lt_iff.mpr (Constructible.cantor_cardLtM (θseq F ⬝ₘ i))
    rw [cardM_eq_self h.1] at hl
    have hk := cardM_isCardinal (powersetM (θseq F ⬝ₘ i))
    have mk := hk.1.1 _ hl
    have cc := joint_cc D ra h ⟨hk,subM_trans h.2 mk⟩
      (cardLeM_of_subM (succ_sub h.1 hk hl)) (cardLeM_of_subM mk)
      (funs_power h) (cardLeM_of_subM (subM_trans subA big)) (fun _ hj => t.prefix hi hj) P
    rw [seq_app _ hi] at cc
    rw [t.step _ hi]
    rw [t.step _ hi] at ccP
    exact cc ccP
  · apply slice_isClosed D rb t.seq_ran _ reg
    · intro j hj
      obtain ⟨hj,hij⟩ := (mem_sepM _).mp hj
      exact (seq_regular F j hj).1.1.1.1 _ (t.tail hj hij)
    · rw [domM_eq_of_isFuncM t.seq_func]
      exact sepM_sub _

theorem Tower.joint_preserved [Countable M] (t : Tower F) (D : M) (P : ForcingPoset M) (cc : ∀ j, j ∈ₘ index M → IsKappaCCM P (F ⬝ₘ j)) {G : Set M}
    (hG : IsGenericFilter (prodPoset P (slicePoset D (seq_regular F))) G) :
    IsCardinalM (embedG _ hG (κ F)) := by
  apply limit_preserved hG t.card.1
  intro a ha
  obtain ⟨i,hi,h⟩ := t.union_iff.mp ha
  exact ⟨_,h,t.next hi,t.joint_split D P (cc i hi) hi⟩

#print axioms Tower.joint_preserved
end E949.PrepTower
