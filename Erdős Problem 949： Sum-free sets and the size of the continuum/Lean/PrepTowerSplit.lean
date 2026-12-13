import PrepTowerSeq
import PrepLayerSplit
import PrepSliceCC
import PrepPreserve
import Erdos1127.Constructible.CH
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.PrepTower
open E949.Layer E949.Prep
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem succ_sub {a b : M} (ha : IsCardinalM a) (hb : IsCardinalM b) (hlt : a ∈ₘ b) :
    succCardM a ⊆ₘ b := by
  have h := succCardM_spec ha
  rcases ord_trichotomy h.1.1 hb.1 with h1|h2|h3
  · exact hb.1.1 _ h1
  · rw [h2]; exact subM_refl _
  · exact (mem_irreflM _ (h.2.2.2 _ h3 hb _ hlt)).elim

theorem split_transport (D : M) {α I A B : M} (reg : regularOn α I)
    (ra : regularOn α A) (rb : regularOn α B)
    (eq : A ∪ₘ B = I) (dis : ∀ j, j ∈ₘ A → ¬ j ∈ₘ B) :
    Nonempty (ForcingPosetIso (slicePoset D reg)
      (prodPoset (slicePoset D ra) (slicePoset D rb))) := by
  subst I
  exact ⟨slice_split_iso D ra rb dis⟩

variable {F i : M}
theorem Tower.seq_ran (t : Tower F) :
    IsFuncM (θseq F) (domM (θseq F)) (ranM (θseq F)) := by
  rw [domM_eq_of_isFuncM t.seq_func]
  constructor
  · intro p hp
    obtain ⟨a,ha,b,_,rfl⟩ := mem_prodM.mp (t.seq_func.1 p hp)
    exact opairM_mem_prodM.mpr ⟨ha,mem_ranM.mpr ⟨a,hp⟩⟩
  · intro a ha
    obtain ⟨b,_,hp,uniq⟩ := t.seq_func.2 a ha
    exact ⟨b,mem_ranM.mpr ⟨a,hp⟩,hp,uniq⟩

theorem Tower.split (t : Tower F) (D : M) (hi : i ∈ₘ index M) :
    SplitAt (slicePoset D (seq_regular F)) (F ⬝ₘ i) := by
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
  refine ⟨reg,_,_,split_transport D (seq_regular F) ra rb eq dis,?_,?_⟩
  · have h := (seq_regular F _ hi).1
    have big : index M ⊆ₘ (θseq F ⬝ₘ i) := by
      rw [seq_app _ hi]
      exact succ_sub omegaM_isCardinal (thetaCard _) (omega_lt_theta _)
    have hl := cardM_lt_iff.mpr (Constructible.cantor_cardLtM (θseq F ⬝ₘ i))
    rw [cardM_eq_self h.1] at hl
    have hk := cardM_isCardinal (powersetM (θseq F ⬝ₘ i))
    have mk := hk.1.1 _ hl
    have cc := slice_cc D ra h ⟨hk,subM_trans h.2 mk⟩
      (cardLeM_of_subM (succ_sub h.1 hk hl)) (cardLeM_of_subM mk)
      (funs_power h) (cardLeM_of_subM (subM_trans subA big)) (fun _ hj => t.prefix hi hj)
    rw [seq_app _ hi] at cc
    rw [t.step _ hi]
    exact cc
  · apply slice_isClosed D rb t.seq_ran _ reg
    · intro j hj
      obtain ⟨hj,hij⟩ := (mem_sepM _).mp hj
      exact (seq_regular F j hj).1.1.1.1 _ (t.tail hj hij)
    · rw [domM_eq_of_isFuncM t.seq_func]
      exact sepM_sub _

theorem Tower.preserved [Countable M] (t : Tower F) (D : M) {G : Set M}
    (hG : IsGenericFilter (slicePoset D (seq_regular F)) G) :
    IsCardinalM (embedG _ hG (κ F)) := by
  apply limit_preserved hG t.card.1
  intro a ha
  obtain ⟨i,hi,h⟩ := t.union_iff.mp ha
  exact ⟨_,h,t.next hi,t.split D hi⟩

theorem seq_zero (F : M) : θseq F ⬝ₘ emptyM M = index M := by
  have hi : emptyM M ∈ₘ index M :=
    indexOrd.1 _ (succCardM_spec omegaM_isCardinal).2.2.1 _ mem_omegaM_zero
  have hr : omegaM M ∪ₘ sUnionM (ranM (restrictM F (emptyM M))) = omegaM M := by
    apply extM
    intro x
    rw [mem_unionM]
    refine ⟨?_,Or.inl⟩
    rintro (h|h)
    · exact h
    obtain ⟨y,hy,_⟩ := mem_sUnionM.mp h
    obtain ⟨a,ha⟩ := mem_ranM.mp hy
    obtain ⟨_,b,hb,_⟩ := mem_restrictM.mp ha
    exact (notMem_emptyM b hb).elim
  rw [seq_app _ hi,θ,hr,cardM_eq_self omegaM_isCardinal]
#print axioms seq_zero
#print axioms Tower.split
#print axioms Tower.preserved
end E949.PrepTower
