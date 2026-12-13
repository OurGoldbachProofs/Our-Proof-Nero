import PrepShape
import PrepMorassParts
import PrepShapePalette
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model E949.CHStage
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC] {κ p e : M}

theorem Valid.edge_count (h : Valid κ p) : CardLeM (edgeCode p) (omegaM M) := by
  have hω : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal,subM_refl _⟩
  have sub := h.2.1.2.2.1
  have cnt := h.2.1.2.2.2.2.2.1
  have hv := cardLeM_trans (cardLeM_of_subM sub) cnt
  let f := fun x => opairM x ((edgeCode p) ⬝ₘ x)
  have df : DefFn1 M f := DefFn1.comp2 Def2.eq (DefFn2.fix_left defFn2_appM (edgeCode p)) defFn2_opairM
  apply cardLeM_trans _ (image_bound df (cardLeM_prod hω hv hv))
  apply cardLeM_of_subM
  intro a ha
  obtain ⟨i,j,c,hi,hj,_,rfl⟩ := h.edge_mem ha
  refine (mem_imageM df).mpr ⟨opairM i j,opairM_mem_prodM.mpr ⟨hi,hj⟩,?_⟩
  unfold f
  rw [appM_eq_of_mem h.2.2.2.1 ha]


theorem shape_mem (h : Valid κ p)
    (he : IsInjM e (fstM (topCode p)) (omegaM M)) : shape p e ∈ₘ palette M := by
  have sub : ∀ X : M, X ⊆ₘ fstM (topCode p) →
      normImg defFn2_appM e X ∈ₘ powersetM (omegaM M) := by
    intro X hx
    apply mem_powersetM.mpr
    intro y hy
    obtain ⟨x,hm,rfl⟩ := (mem_imageM _).mp hy
    exact appM_mem he.1 (hx x hm)
  have nodesmall : ∀ n, n ⊆ₘ nodeCode p →
      normImg defNormNode e n ∈ₘ smallSub (omegaM M)
        (powersetM (omegaM M) ×ₘ succCardM (omegaM M)) := by
    intro n hn
    apply mem_smallSub.mpr
    refine ⟨?_,image_bound (defNormNode.fix_left e)
      (cardLeM_trans (cardLeM_of_subM hn) h.2.1.2.2.2.2.1)⟩
    intro z hz
    obtain ⟨a,ha,rfl⟩ := (mem_imageM _).mp hz
    have ha' := hn _ ha
    apply opairM_mem_prodM.mpr
    refine ⟨sub _ (h.2.1.2.1 _ ha'),?_⟩
    obtain ⟨X,r,_,rfl⟩ := h.node_mem ha'
    rw [sndM_opairM]
    exact r.property
  unfold palette shape
  simp only [opairM_mem_prodM]
  refine ⟨⟨⟨⟨nodesmall _ (subM_refl _),nodesmall _ h.2.1.2.2.2.1⟩,
      sub _ (subM_refl _),sub _ h.2.1.2.2.1⟩,?_⟩,?_⟩
  · refine mem_smallSub.mpr ⟨?_,image_bound (defNormEdge.fix_left e) h.edge_count⟩
    intro a ha
    obtain ⟨b,hb,rfl⟩ := (mem_imageM _).mp ha
    obtain ⟨i,j,c,hi,hj,_,rfl⟩ := h.edge_mem hb
    simp only [normEdge,fstM_opairM,sndM_opairM,opairM_mem_prodM]
    exact ⟨⟨appM_mem he.1 (h.2.1.2.2.1 i hi),appM_mem he.1 (h.2.1.2.2.1 j hj)⟩,c.property⟩
  · obtain ⟨X,r,_,ht⟩ := h.top_mem
    rw [ht,sndM_opairM]
    exact r.property
#print axioms shape_mem
end E949.Prep.Code
