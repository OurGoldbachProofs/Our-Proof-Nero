import PrepMasterOrder
import PrepMorassValid
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
noncomputable def poset (κ : M) : ForcingPoset M := appendTop (conditions κ)

theorem mem_poset {κ p : M} : p ∈ₘ (poset κ).P ↔ p = emptyM M ∨ Valid κ p := by
  change p ∈ₘ insertM (emptyM M) (conditions κ) ↔ _
  rw [mem_insertM,mem_conditions]

theorem ple_poset {κ p q : M} : ple (poset κ) q p ↔
    (q ∈ₘ (poset κ).P ∧ p ∈ₘ (poset κ).P) ∧ Below q p := relation_iff

theorem nodes_sub {n m : M} (h : n ⊆ₘ m) : nodes n ⊆ nodes m := by
  rintro z ⟨x,hx,ht⟩
  exact ⟨x,hx,h _ ht⟩

theorem Stronger.decode {κ p q : M} {a b : Approx M (Level M)}
    (h : Stronger q p) (hp : Represents κ p a) (hq : Represents κ q b) :
    b.Extends a := by
  obtain ⟨hn,_,hv,hs,he,back⟩ := h
  have vs : a.mat.verts ⊆ b.mat.verts := by
    rw [← hp.vertices,← hq.vertices]
    exact points_sub.mpr hv
  refine ⟨⟨?_,?_⟩,vs,?_,?_⟩
  · rw [← hp.nodesEq,← hq.nodesEq]
    exact nodes_sub hn
  · intro y hy x hx hyx
    have sub := hyx.trans (a.greatest.2 _ hx)
    rw [← hq.nodesEq] at hy
    obtain ⟨Y,e,tag⟩ := hy
    rw [← hp.nodesEq]
    refine ⟨Y,e,back _ tag ?_⟩
    rw [fstM_opairM]
    apply points_sub.mp
    rwa [e,hp.coords]
  · rw [← hp.sides,← hq.sides]
    exact nodes_sub hs
  · intro i hi j hj ne
    apply (hq.edgeEq i (vs hi) j (vs hj) ne _).mp
    exact he _ ((hp.edgeEq i hi j hj ne _).mpr rfl)

#print axioms Stronger.decode
end E949.Prep.Code
