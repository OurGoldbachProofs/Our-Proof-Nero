import Erdos1127.Cohen.DeltaSystem
import Erdos1127.Forcing.Cardinals
import CHSelect

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Constructible Erdos1127.Cohen Erdos1127.Forcing
open scoped FirstOrder

namespace E949.LargeDelta

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {κ I : M}

theorem small_iff (hc : IsCardinalM κ) (X : M) :
    ¬ CardLeM κ X ↔ cardM X ∈ₘ κ := by
  rw [← cardM_le_iff, cardM_eq_self hc]
  constructor
  · intro h
    rcases ord_trichotomy (cardM_isCardinal X).1 hc.1 with lt | eq | gt
    · exact lt
    · exact (h (by rw [eq]; exact subM_refl _)).elim
    · exact (h ((cardM_isCardinal X).1.1 _ gt)).elim
  · exact fun lt h => mem_irreflM _ (h _ lt)

private theorem joint_bound {a b : M} (hc : IsCardinalM κ) (ha : a ∈ₘ κ) (hb : b ∈ₘ κ)
    (ca : IsInfCardinalM a) (cb : IsCardinalM b) :
    ∃ c, c ∈ₘ κ ∧ IsInfCardinalM c ∧ a ⊆ₘ c ∧ b ⊆ₘ c := by
  rcases ord_trichotomy ca.1.1 cb.1 with lt | eq | gt
  · have h := cb.1.1 _ lt
    exact ⟨b,hb,⟨cb,subM_trans ca.2 h⟩,h,subM_refl b⟩
  · subst b
    exact ⟨a,ha,ca,subM_refl a,subM_refl a⟩
  · exact ⟨a,ha,ca,subM_refl a,ca.1.1.1 _ gt⟩

/-- Internal regularity bounds a union of fewer than κ sets, all of size below κ. -/
theorem small_union (reg : IsRegularCardM κ) (unc : omegaM M ∈ₘ κ)
    (idx : ¬ CardLeM κ I) (parts : ∀ X, X ∈ₘ I → ¬ CardLeM κ X) :
    ¬ CardLeM κ (sUnionM I) := by
  have hc := reg.1.1
  have hi := (small_iff hc I).mp idx
  obtain ⟨e,he⟩ := cardM_cardEq I
  have hf : DefFn1 M (fun i => cardM (e ⬝ₘ i)) :=
    (DefFn2.fix_left defFn2_appM e).comp defFn1_cardM
  have hm : ∀ i, i ∈ₘ cardM I → cardM (e ⬝ₘ i) ∈ₘ κ :=
    fun i h => (small_iff hc _).mp (parts _ (appM_mem he.1.1 h))
  obtain ⟨δ,hδ,bd⟩ := reg.2 (cardM I) (mkFuncM (cardM I) hf) hi (isFuncM_mkFuncM hf hm)
  have ho := isOrdinalM_mem hc.1 hδ
  have hd : cardM δ ∈ₘ κ := by
    rcases (ord_sub_iff (cardM_isCardinal δ).1 ho).mp (cardM_sub_ord ho) with lt | eq
    · exact hc.1.1 _ hδ _ lt
    · rwa [eq]
  obtain ⟨a,ha,ca,_,ia⟩ := joint_bound hc unc hi ⟨omegaM_isCardinal,subM_refl _⟩ (cardM_isCardinal I)
  obtain ⟨b,hb,cb,ab,db⟩ := joint_bound hc ha hd ca (cardM_isCardinal δ)
  have idxb : CardLeM I b :=
    cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq I)))
      (cardLeM_of_subM (subM_trans ia ab))
  have bound : CardLeM (sUnionM I) b := by
    refine cardLeM_sUnion cb idxb ?_
    intro X hX
    obtain ⟨i,hi',rfl⟩ := he.2 X hX
    have lt := bd i hi'
    rw [appM_mkFuncM hf hm hi'] at lt
    exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _)))
      (cardLeM_trans (cardLeM_of_subM (ho.1 _ lt))
        (cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq δ))) (cardLeM_of_subM db)))
  exact fun big => not_cardLeM_of_ord_lt hc hb (cardLeM_trans big bound)

/-- A definable cover by fewer than κ classes has a large member. -/
theorem large_class (reg : IsRegularCardM κ) (unc : omegaM M ∈ₘ κ)
    {F : M} (big : CardLeM κ F) (idx : ¬ CardLeM κ I)
    {g : M → M} (hg : DefFn1 M g)
    (cover : ∀ x, x ∈ₘ F → ∃ i, i ∈ₘ I ∧ x ∈ₘ g i) :
    ∃ i, i ∈ₘ I ∧ CardLeM κ (g i) := by
  by_contra no
  have size : ¬ CardLeM κ (imageM I hg) :=
    fun h => idx (cardLeM_trans h (cardLeM_imageM I hg))
  have parts : ∀ X, X ∈ₘ imageM I hg → ¬ CardLeM κ X := by
    intro X hX h
    obtain ⟨i,hi,rfl⟩ := (mem_imageM hg).mp hX
    exact no ⟨i,hi,h⟩
  apply small_union reg unc size parts
  apply cardLeM_trans big
  apply cardLeM_of_subM
  intro x hx
  obtain ⟨i,hi,hxi⟩ := cover x hx
  exact mem_sUnionM.mpr ⟨g i,(mem_imageM hg).mpr ⟨i,hi,rfl⟩,hxi⟩

#print axioms small_union
#print axioms large_class
end E949.LargeDelta

