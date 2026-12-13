import PrepMasterDecode
import PrepMorassParts
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {κ p q : M} {a b : Approx M (Level M)}

theorem stronger_of_extends (vp : Valid κ p) (vq : Valid κ q)
    (hp : Represents κ p a) (hq : Represents κ q b) (e : b.Extends a) :
    Stronger q p := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨X,r,_,rfl⟩ := vp.node_mem hz
    exact (hq.node_iff X r).mpr (e.1.1 ((hp.node_iff X r).mp hz))
  · apply points_sub.mp
    rw [hp.coords,hq.coords]
    exact b.greatest.2 _ (e.1.1 a.greatest.1)
  · apply points_sub.mp
    rw [hp.vertices,hq.vertices]
    exact e.2.1
  · intro z hz
    obtain ⟨X,r,_,rfl⟩ := vp.side_mem hz
    exact (hq.side_iff X r).mpr (e.2.2.1 ((hp.side_iff X r).mp hz))
  · intro z hz
    obtain ⟨i,j,c,hi,hj,ne,rfl⟩ := vp.edge_mem hz
    have u := (hp.vertex_iff i).mp hi
    have v := (hp.vertex_iff j).mp hj
    apply (hq.edgeEq i (e.2.1 u) j (e.2.1 v) ne c).mpr
    rw [e.2.2.2 i u j v ne]
    exact (hp.edgeEq i u j v ne c).mp hz
  · intro z hz hsub
    obtain ⟨X,r,_,rfl⟩ := vq.node_mem hz
    rw [fstM_opairM] at hsub
    apply (hp.node_iff X r).mpr
    apply e.1.2 _ ((hq.node_iff X r).mp hz) _ a.greatest.1
    change points X ⊆ a.top.1
    rw [← hp.coords]
    exact points_sub.mpr hsub

theorem Valid.ne_empty (h : Valid κ p) : p ≠ emptyM M := by
  intro he
  have eq := h.normal
  unfold pack at eq
  have ht : pairM (nodeCode p) (nodeCode p) ∈ₘ p := by
    conv_rhs => rw [eq]
    exact mem_pairM.mpr (.inl rfl)
  exact notMem_emptyM _ (he ▸ ht)

theorem ple_iff_extends (vp : Valid κ p) (vq : Valid κ q)
    (hp : Represents κ p a) (hq : Represents κ q b) :
    ple (poset κ) q p ↔ b.Extends a := by
  rw [ple_poset]
  exact ⟨fun h => ((h.2.resolve_left vp.ne_empty).2).decode hp hq,
    fun e => ⟨⟨mem_poset.mpr (.inr vq),mem_poset.mpr (.inr vp)⟩,
      .inr ⟨vq.ne_empty,stronger_of_extends vp vq hp hq e⟩⟩⟩

#print axioms ple_iff_extends
end E949.Prep.Code
