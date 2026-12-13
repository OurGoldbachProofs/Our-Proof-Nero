import PrepMorassReverse
import PrepMorassEdges
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]


theorem represent {κ n X : M} (a : Approx M (Level M))
    (bd : Bounded κ n) (cn : CardLeM n (omegaM M)) (ct : CardLeM X (omegaM M))
    (en : nodes n = a.nodes) (et : points X = a.top.1) :
    ∃ p, Valid κ p ∧ Represents κ p a := by
  have top : tagged n X a.top.2.val := by
    rw [← mem_nodes n X a.top.2,en,et]
    exact a.greatest.1
  have sub := mem_powersetM.mp (opairM_mem_prodM.mp (bd _ top)).1
  obtain ⟨v,fv,ev⟩ := finite_realize a.mat.finiteV
  change points v = a.mat.verts at ev
  obtain ⟨s,fs,sn,es⟩ := side_exists bd a.mat.side a.mat.finiteS (en.symm ▸ a.active)
  obtain ⟨e,ee⟩ := exact_edges a
  have vx : v ⊆ₘ X := points_sub.mp (by rw [ev,et]; exact a.support)
  have vk : v ⊆ₘ κ := fun i hi => sub i (vx i hi)
  have eb : e ⊆ₘ ((κ ×ₘ κ) ×ₘ succCardM (omegaM M)) := by
    intro z hz
    obtain ⟨i,hi,j,hj,ne,rfl⟩ := (ee z).mp hz
    rw [← ev] at hi hj
    exact opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨vk i hi,vk j hj⟩,(a.mat.col i j).property⟩
  let p := pack n (opairM X a.top.2.val) v s e
  have hu : p ∈ₘ universeM κ := by
    exact opairM_mem_prodM.mpr ⟨mem_powersetM.mpr bd,opairM_mem_prodM.mpr ⟨bd _ top,
      opairM_mem_prodM.mpr ⟨mem_powersetM.mpr vk,opairM_mem_prodM.mpr
        ⟨mem_powersetM.mpr (fun i hi => bd i (sn i hi)),mem_powersetM.mpr eb⟩⟩⟩⟩
  have pat : pattern p := by
    simp only [pattern,p,pack_node,pack_top,pack_vert,pack_side,fstM_opairM]
    refine ⟨top,?_,vx,sn,cn,ct,fv,fs⟩
    intro z hz
    obtain ⟨Y,r,_,rfl⟩ := bd.unpack hz
    rw [fstM_opairM]
    apply points_sub.mp
    rw [et]
    exact a.greatest.2 (points Y,r) (en ▸ (mem_nodes n Y r).mpr hz)
  have law : laws (nodeCode p) := by
    rw [show nodeCode p = n by simp [p] ]
    exact laws_of_good bd (en.symm ▸ a.good)
  have pa : paint p := by
    simp only [paint,p,pack_edge,pack_top,pack_side,pack_vert,sndM_opairM]
    refine ⟨ee.func,?_,?_⟩
    · intro i j
      rw [ee.dom,← ev]; rfl
    · intro z hz
      obtain ⟨i,hi,j,hj,ne,rfl⟩ := (ee _).mp hz
      simp only [fstM_opairM,sndM_opairM]
      refine ⟨ee.iff.mpr ⟨hj,hi,ne.symm,congrArg Level.val (a.mat.symm i j)⟩,a.low i hi j hj ne,?_⟩
      intro b hb
      obtain ⟨Y,r,_,rfl⟩ := bd.unpack (sn b hb)
      rw [fstM_opairM,sndM_opairM]
      exact a.mat.bound (points Y,r) (es ▸ (mem_nodes s Y r).mpr hb) i hi j hj ne
  refine ⟨p,⟨hu,pat,law,pa⟩,?_⟩
  constructor <;> simp only [p,pack_node,pack_top,pack_side,pack_vert,pack_edge,fstM_opairM,focus_pack,colour_pack]
  · exact et
  · exact sub
  · exact cn
  · exact ct
  · exact en
  · exact ev
  · exact es
  · intro i hi j hj ne c
    symm
    exact ⟨fun eq => (ee.iff.mpr ⟨hi,hj,ne,congrArg Level.val eq.symm⟩),
      fun m => (show c = a.mat.col i j from Subtype.ext (ee.iff.mp m).2.2.2).symm⟩
#print axioms represent
end E949.Prep.Code
