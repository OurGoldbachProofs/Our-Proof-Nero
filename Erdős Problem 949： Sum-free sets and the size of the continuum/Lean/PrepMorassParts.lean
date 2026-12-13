import PrepMorassValid
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {κ p : M} (h : Valid κ p)
include h

theorem Valid.parts :
    p = pack (nodeCode p) (topCode p) (vertCode p) (sideCode p) (edgeCode p) ∧
    nodeCode p ⊆ₘ (powersetM κ ×ₘ succCardM (omegaM M)) ∧
    topCode p ∈ₘ (powersetM κ ×ₘ succCardM (omegaM M)) ∧
    vertCode p ⊆ₘ κ ∧ sideCode p ⊆ₘ (powersetM κ ×ₘ succCardM (omegaM M)) ∧
    edgeCode p ⊆ₘ ((κ ×ₘ κ) ×ₘ succCardM (omegaM M)) := by
  obtain ⟨n,hn,a,ha,rfl⟩ := mem_prodM.mp h.1
  obtain ⟨t,ht,b,hb,rfl⟩ := mem_prodM.mp ha
  obtain ⟨v,hv,c,hc,rfl⟩ := mem_prodM.mp hb
  obtain ⟨s,hs,e,he,rfl⟩ := mem_prodM.mp hc
  simp only [nodeCode,topCode,vertCode,sideCode,edgeCode,fstM_opairM,sndM_opairM]
  exact ⟨rfl,mem_powersetM.mp hn,ht,mem_powersetM.mp hv,mem_powersetM.mp hs,mem_powersetM.mp he⟩

theorem Valid.normal : p = pack (nodeCode p) (topCode p) (vertCode p) (sideCode p) (edgeCode p) :=
  h.parts.1

theorem Valid.node_mem {a : M} (ha : a ∈ₘ nodeCode p) :
    ∃ X : M, ∃ r : Level M, X ⊆ₘ κ ∧ a = opairM X r.val := by
  obtain ⟨X,hx,r,hr,e⟩ := mem_prodM.mp (h.parts.2.1 a ha)
  exact ⟨X,⟨r,hr⟩,mem_powersetM.mp hx,e⟩

theorem Valid.side_mem {a : M} (ha : a ∈ₘ sideCode p) :
    ∃ X : M, ∃ r : Level M, X ⊆ₘ κ ∧ a = opairM X r.val :=
  h.node_mem (h.2.1.2.2.2.1 _ ha)

theorem Valid.top_mem :
    ∃ X : M, ∃ r : Level M, X ⊆ₘ κ ∧ topCode p = opairM X r.val :=
  h.node_mem h.2.1.1

theorem Valid.edge_mem {a : M} (ha : a ∈ₘ edgeCode p) :
    ∃ i j : M, ∃ c : Level M, i ∈ₘ vertCode p ∧ j ∈ₘ vertCode p ∧ i ≠ j ∧
      a = opairM (opairM i j) c.val := by
  obtain ⟨z,hz,c,hc,rfl⟩ := mem_prodM.mp (h.parts.2.2.2.2.2 a ha)
  obtain ⟨i,_,j,_,rfl⟩ := mem_prodM.mp hz
  obtain ⟨hi,hj,ne⟩ := (h.2.2.2.2.1 i j).mp (mem_domM.mpr ⟨c,ha⟩)
  exact ⟨i,j,⟨c,hc⟩,hi,hj,ne,rfl⟩

theorem Valid.color_exists {i j : M} (hi : i ∈ₘ vertCode p) (hj : j ∈ₘ vertCode p) (ne : i ≠ j) :
    ∃ c : Level M, coloured p i j c := by
  have hd := (h.2.2.2.2.1 i j).mpr ⟨hi,hj,ne⟩
  obtain ⟨c,hc,he,_⟩ := h.2.2.2.1.2 _ hd
  exact ⟨⟨c,hc⟩,he⟩

theorem Valid.color_unique {i j : M} {c d : Level M} (hc : coloured p i j c)
    (hd : coloured p i j d) : c = d :=
  Subtype.ext ((appM_eq_of_mem h.2.2.2.1 hc).symm.trans (appM_eq_of_mem h.2.2.2.1 hd))

#print axioms Valid.edge_mem
end E949.Prep.Code
