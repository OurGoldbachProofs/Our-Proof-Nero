import PrepMorassVertex
import PrepRaise
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]



theorem vertex_dense [Countable M] (wf : WellFounded (L_ZFC.Mem (M := M)))
    {κ p i : M} (hp : p ∈ₘ (poset κ).P) (hi : i ∈ₘ κ) :
    ∃ q, ple (poset κ) q p ∧ Valid κ q ∧ i ∈ₘ vertCode q := by
  rcases mem_poset.mp hp with rfl|vp
  · obtain ⟨q,vq,hq⟩ := start_vertex hi
    exact ⟨q,ple_poset.mpr ⟨⟨mem_poset.mpr (.inr vq),hp⟩,.inl rfl⟩,vq,hq⟩
  by_cases hx : i ∈ₘ fstM (topCode p)
  · obtain ⟨a,rep⟩ := vp.rep wf
    exact add_vertex vp rep (by rw [← rep.coords]; exact hx)
  obtain ⟨r,vr,s,hr,_⟩ := raise_top wf vp hi hx ⊥
  obtain ⟨b,rep⟩ := vr.rep wf
  obtain ⟨q,le,vq,hq⟩ := add_vertex (i := i) vr rep (by rw [← rep.coords]; exact hr)
  exact ⟨q,ple_trans _ le (ple_poset.mpr ⟨⟨mem_poset.mpr (.inr vr),hp⟩,.inr ⟨vr.ne_empty,s⟩⟩),vq,hq⟩

#print axioms vertex_dense
end E949.Prep.Code
