import PrepLimitCap
import PrepLimitStep
import PrepMasterSucc
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem cap_code {κ X N : M} (u : Level M) {p : ℕ → M}
    (vp : ∀ i, Valid κ (p i)) {a : ℕ → Approx M (Level M)}
    (hp : ∀ i, Represents κ (p i) (a i))
    (ext : ∀ n, EndExtension (a n).nodes (a (n+1)).nodes)
    (grow : ∀ n, (a n).top.1 ⊂ (a (n+1)).top.1)
    (above : ∀ n, (a n).top.2 < u)
    (cx : CardLeM X (omegaM M)) (cn : CardLeM N (omegaM M))
    (mx : ∀ x, x ∈ₘ X ↔ ∃ i, x ∈ₘ fstM (topCode (p i)))
    (mn : ∀ z, z ∈ₘ N ↔ ∃ i, z ∈ₘ nodeCode (p i)) :
    ∃ q, Valid κ q ∧ Stronger q (p 0) ∧ topCode q ∈ₘ sideCode q ∧
      topCode q = opairM X u.val ∧ nodeCode q = insertM (opairM X u.val) N ∧
      ∀ n, nodeCode (p n) ⊆ₘ nodeCode q ∧ fstM (topCode (p n)) ⊆ₘ fstM (topCode q) ∧
        ∀ y, y ∈ₘ nodeCode q → fstM y ⊆ₘ fstM (topCode (p n)) → y ∈ₘ nodeCode (p n) := by
  obtain ⟨b,bn,bt,be,bv,bc,bs⟩ := approx_cap a ext grow u above
  have ex : points X = ⋃ i, (a i).top.1 := by
    ext x
    change x ∈ₘ X ↔ _
    rw [mx,Set.mem_iUnion]
    exact exists_congr fun i => by rw [← (hp i).coords]; rfl
  have en : nodes N = ⋃ i, (a i).nodes := by
    ext y
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨Z,hz,tag⟩
      obtain ⟨i,hi⟩ := (mn _).mp tag
      exact ⟨i,(hp i).nodesEq ▸ (show y ∈ nodes (nodeCode (p i)) from ⟨Z,hz,hi⟩)⟩
    · rintro ⟨i,hi⟩
      rw [← (hp i).nodesEq] at hi
      obtain ⟨Z,hz,tag⟩ := hi
      exact ⟨Z,hz,(mn _).mpr ⟨i,tag⟩⟩
  have sub : X ⊆ₘ κ := by
    intro x hx
    obtain ⟨i,hi⟩ := (mx x).mp hx
    exact (hp i).universeBound x hi
  let t := opairM X u.val
  have bd : Bounded κ (insertM t N) := by
    intro z hz
    rcases mem_insertM.mp hz with rfl|hz
    · exact opairM_mem_prodM.mpr ⟨mem_powersetM.mpr sub,u.property⟩
    obtain ⟨i,hi⟩ := (mn _).mp hz
    exact (vp i).parts.2.1 _ hi
  have ct : CardLeM (insertM t N) (omegaM M) := by
    have eq : insertM t N = pairM t t ∪ₘ N := by
      apply extM
      intro z
      simp only [mem_insertM,mem_unionM,mem_pairM,or_self]
    rw [eq]
    exact cardLeM_union ⟨omegaM_isCardinal,fun _ x => x⟩ (CH.countable_singleton _) cn
  have nb : nodes (insertM t N) = b.nodes := by
    unfold t
    rw [nodes_insert,ex,en,bn]
  have xb : points X = b.top.1 := by rw [bt]; exact ex
  obtain ⟨q,vq,hq⟩ := represent b bd ct cx nb xb
  have xt : fstM (topCode q) = X := points_inj (hq.coords.trans xb.symm)
  have qt : topCode q = opairM X u.val := by
    have h : topCode q = opairM (fstM (topCode q)) b.top.2.val := hq.top
    rwa [xt,bt] at h
  refine ⟨q,vq,stronger_of_extends (vp 0) vq (hp 0) hq ⟨be 0,?_,?_,?_⟩,
    ?_,qt,node_unique vq hq bd nb,fun n => lift_nodes (vp n) vq (hp n) hq (be n)⟩
  · rw [bv]
  · rw [bs]; exact Set.subset_insert _ _
  · intro i _ j _ _
    rw [bc]
  · rw [qt]
    apply (hq.side_iff X u).mpr
    rw [bs,xb]
    exact Or.inl (by rw [bt])

#print axioms cap_code
end E949.Prep.Code
