import EncColorPull
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Cohen Erdos1127.Constructible
open scoped FirstOrder
namespace E949.Double
open E949.Enc E949.Enc.Colors
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem tag_def {size enum : M → M} (hs : DefFn1 M size) (he : DefFn1 M enum) (Q : M) :
    DefFn1 M (fun x => pullVec (size x) (enum x) Q x) := by
  have d : Def2 M (fun x t => matchAt (enum x) x t) :=
    curry₂ (comp₃ match_def (defFn1_fstM.comp he) defFn1_fstM defFn1_sndM)
  have c := CH.family_mem_def (hs.comp2 (DefFn1.const Q) defFn2_prodM)
  apply Def2.iff_of_equiv (R := fun x A => ∀ t, t ∈ₘ A ↔
    t ∈ₘ (size x ×ₘ Q) ∧ matchAt (enum x) x t)
  · intro x A
    constructor
    · intro h
      exact extM (fun t => (pullVec_iff _ _ _ _ _).trans (h t).symm)
    · rintro rfl t
      exact pullVec_iff _ _ _ _ _
  · exact Def2.all_of_def3 ((Def3.of_def2_12 Def2.mem.swap).iff
      ((Def3.of_def2_02 c).and (Def3.of_def2_02 d)))

theorem tag_count {Q : M} (hq : CardLeM Q (omegaM M)) :
    CardLeM (finSubM (omegaM M ×ₘ Q)) (omegaM M) := by
  have o : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal, subM_refl _⟩
  exact cardLeM_finSubM o (cardLeM_prod o (cardLeM_of_subM (subM_refl _)) hq)

theorem tag_mem {n f Q x X : M} (hn : n ∈ₘ omegaM M) (_hf : IsBijM f n X)
    (hx : x ∈ₘ finSubM (X ×ₘ Q)) :
    pullVec n f Q x ∈ₘ finSubM (omegaM M ×ₘ Q) := by
  have fin : IsFiniteM (imageM x defFn1_sndM) := by
    by_contra hi
    exact (isInfiniteM_iff_omegaM_le.mpr
      (cardLeM_trans (isInfiniteM_iff_omegaM_le.mp hi)
        (cardLeM_imageM x defFn1_sndM))) (mem_finSubM.mp hx).2
  refine mem_finSubM.mpr ⟨?_,isFiniteM_of_subM ?_
    (isFiniteM_prod (show IsFiniteM n from ⟨_,hn,cardEqM_refl _⟩) fin)⟩
  · intro t ht
    obtain ⟨i,hi,q,hq,rfl⟩ := mem_prodM.mp ((pullVec_iff _ _ _ _ _).mp ht).1
    exact opairM_mem_prodM.mpr ⟨omegaM_isOrdinal.1 _ hn _ hi,hq⟩
  · intro t ht
    obtain ⟨i,hi,q,hq,rfl⟩ := mem_prodM.mp ((pullVec_iff _ _ _ _ _).mp ht).1
    exact opairM_mem_prodM.mpr ⟨hi,(mem_imageM defFn1_sndM).mpr
      ⟨_,(pullVec_pair.mp ht).2,sndM_opairM _ _⟩⟩

theorem tag_eq {n f g Q x y : M} (eq : pullVec n f Q x = pullVec n g Q y)
    {i q : M} (hi : i ∈ₘ n) (hq : q ∈ₘ Q) :
    opairM (f ⬝ₘ i) q ∈ₘ x ↔ opairM (g ⬝ₘ i) q ∈ₘ y := by
  have h := congrArg (fun t => opairM i q ∈ₘ t) eq
  simpa only [pullVec_pair,hi,hq,true_and] using Iff.of_eq h

#print axioms tag_def
#print axioms tag_mem
#print axioms tag_count
#print axioms tag_eq
end E949.Double
