import PrepLayerReads
open FirstOrder FirstOrder.Language Erdos1127
open scoped FirstOrder
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
namespace E949.Layer
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
  (P : ForcingPoset M) (D : M) {θ I : M} (hθ : regularOn θ I)
  {G : Set M} (hG : IsGenericFilter (prodPoset P (slicePoset D hθ)) G)

local notation "ℙ" => prodPoset P (slicePoset D hθ)
local notation "ι" => embedG ℙ hG


theorem reads_ground (i x b : M) (hi : i ∈ₘ I) :
    reads (mkExt ℙ hG ⟨Gdot ℙ,isPName_Gdot ℙ⟩) (opairM (ι (opairM i x)) (ι b)) ↔
      ∃ q ∈ projRightG G, opairM x b ∈ₘ (q ⬝ₘ i) := by
  have proj := isGenericFilter_projRightG hG
  have eq : ∀ q ∈ projRightG G, (ι q ⬝ₘ ι i) = ι (q ⬝ₘ i) :=
    fun q hq => embedG_appM ℙ hG ((mem_slicePoset_iff D hθ).mp (proj.sub_P q hq)).1 hi
  simp only [reads, embedG_opairM, fstM_opairM, sndM_opairM]
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨u,hu,rfl⟩ := (mem_Gdot_iff ℙ hG _).mp hp
    obtain ⟨a,_,q,_,rfl⟩ := mem_prodM.mp (hG.sub_P _ hu)
    have hq : q ∈ projRightG G := ⟨a,hu⟩
    rw [embedG_opairM, sndM_opairM, eq q hq, ← embedG_opairM] at h
    exact ⟨q,hq,(embedG_mem_iff ℙ hG).mp h⟩
  · rintro ⟨q,hq,h⟩
    obtain ⟨p,hp⟩ := hq
    refine ⟨ι (opairM p q),(mem_Gdot_iff ℙ hG _).mpr ⟨_,hp,rfl⟩,?_⟩
    rw [embedG_opairM, sndM_opairM, eq q ⟨p,hp⟩, ← embedG_opairM]
    exact (embedG_mem_iff ℙ hG).mpr h

theorem generic_function (seq : IsFuncM θ (domM θ) (ranM θ)) (hi : I ⊆ₘ domM θ) :
    ∃ f : ForcingExt ℙ hG, IsFuncM f (ι (I ×ₘ D)) (ι (sUnionM (ranM θ))) ∧
      ∀ p q, opairM p q ∈ G → ∀ i, i ∈ₘ I → ∀ x b, opairM x b ∈ₘ (q ⬝ₘ i) →
        (f ⬝ₘ ι (opairM i x)) = ι b := by
  let f := sepM ((ι (I ×ₘ D)) ×ₘ (ι (sUnionM (ranM θ)))) (reads_def (mkExt ℙ hG ⟨Gdot ℙ,isPName_Gdot ℙ⟩))
  have proj := isGenericFilter_projRightG hG
  have entry : ∀ q ∈ projRightG G, ∀ i, i ∈ₘ I → ∀ x b, opairM x b ∈ₘ (q ⬝ₘ i) →
      ι b ∈ₘ ι (sUnionM (ranM θ)) ∧ opairM (ι (opairM i x)) (ι b) ∈ₘ f := by
    intro q hq i hiq x b hx
    have c := ((mem_slicePoset_iff D hθ).mp (proj.sub_P _ hq)).2 i hiq
    have he := opairM_mem_prodM.mp (c.1.1 _ hx)
    have hb := (embedG_mem_iff ℙ hG).mpr
      (mem_sUnionM.mpr ⟨_,appM_mem seq (hi _ hiq),he.2⟩)
    exact ⟨hb,(mem_sepM _).mpr ⟨opairM_mem_prodM.mpr
      ⟨(embedG_mem_iff ℙ hG).mpr (opairM_mem_prodM.mpr ⟨hiq,c.2.1 _ he.1⟩),hb⟩,
       (reads_ground P D hθ hG i x b hiq).mpr ⟨q,hq,hx⟩⟩⟩
  have hf : IsFuncM f (ι (I ×ₘ D)) (ι (sUnionM (ranM θ))) := by
    refine ⟨sepM_sub _,?_⟩
    intro z hz
    obtain ⟨w,hw,rfl⟩ := (mem_embedG_iff ℙ hG _ _).mp hz
    obtain ⟨i,hj,x,hx,rfl⟩ := mem_prodM.mp hw
    obtain ⟨p,hp,b,hb⟩ := decide proj seq hj (hi _ hj) hx
    obtain ⟨m,n⟩ := entry p hp i hj x b hb
    refine ⟨_,m,n,?_⟩
    intro a ha
    have hh := (mem_sepM _).mp ha
    obtain ⟨c,_,rfl⟩ := (mem_embedG_iff ℙ hG _ _).mp (opairM_mem_prodM.mp hh.1).2
    obtain ⟨q,hq,hc⟩ := (reads_ground P D hθ hG i x c hj).mp hh.2
    rw [unique proj hj hq hp hc hb]
  exact ⟨f,hf,fun p q hp i hj x b hb => appM_eq_of_mem hf (entry q ⟨p,hp⟩ i hj x b hb).2⟩

#print axioms generic_function
end E949.Layer

