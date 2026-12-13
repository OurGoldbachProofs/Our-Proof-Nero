import EncVectorInternal
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC] {ι : Type} {idx : ι → M} {rat : ℚ → M}
    {E K Q z v : M} {x : ι → ℚ}

theorem dom_graph (hv : members v = Graph idx rat x) :
    members (domM v) = idx '' {i | x i ≠ 0} := by
  ext a
  change a ∈ₘ domM v ↔ _
  rw [mem_domM]
  constructor
  · rintro ⟨b,hb⟩
    change opairM a b ∈ members v at hb
    rw [hv] at hb
    obtain ⟨i,hi,he⟩ := hb
    exact ⟨i,hi,(opairM_inj he).1.symm⟩
  · rintro ⟨i,hi,rfl⟩
    refine ⟨rat (x i),?_⟩
    change _ ∈ members v
    rw [hv]
    exact ⟨i,hi,rfl⟩

theorem vector_subspace (sub : E ⊆ₘ K) :
    v ∈ₘ vectors E Q z ↔ v ∈ₘ vectors K Q z ∧ domM v ⊆ₘ E := by
  rw [mem_vectors,mem_vectors]
  constructor
  · rintro ⟨fin,prod,uniq⟩
    refine ⟨⟨fin,?_,uniq⟩,?_⟩
    · intro p hp
      obtain ⟨i,hi,q,hq,rfl⟩ := mem_prodM.mp (prod p hp)
      exact opairM_mem_prodM.mpr ⟨sub i hi,hq⟩
    · intro i hi
      obtain ⟨q,hq⟩ := mem_domM.mp hi
      exact (opairM_mem_prodM.mp (prod _ hq)).1
  · rintro ⟨⟨fin,prod,uniq⟩,dom⟩
    refine ⟨fin,?_,uniq⟩
    intro p hp
    obtain ⟨i,_,q,hq,rfl⟩ := mem_prodM.mp (prod p hp)
    exact opairM_mem_prodM.mpr ⟨dom i (mem_domM.mpr ⟨q,hp⟩),hq⟩

theorem restrict_graph (hv : members v = Graph idx rat x) {D : Set ι}
    (hd : ∀ i, idx i ∈ₘ E ↔ i ∈ D) :
    members (restrictM v E) = Graph idx rat (D.indicator x) := by
  classical
  ext p
  change p ∈ₘ restrictM v E ↔ _
  rw [mem_restrictM]
  constructor
  · rintro ⟨hp,a,ha,b,he⟩
    change p ∈ members v at hp
    rw [hv] at hp
    obtain ⟨i,hi,hp⟩ := hp
    have e := (opairM_inj (hp.symm.trans he)).1
    have h := (hd i).mp (e.symm ▸ ha)
    exact ⟨i,by rwa [Set.indicator_of_mem h],by rwa [Set.indicator_of_mem h]⟩
  · rintro ⟨i,hi,rfl⟩
    have h : i ∈ D := by
      by_contra hn
      exact hi (Set.indicator_of_notMem hn _)
    rw [Set.indicator_of_mem h] at hi ⊢
    refine ⟨?_,idx i,(hd i).mpr h,_,rfl⟩
    change _ ∈ members v
    rw [hv]
    exact ⟨i,hi,rfl⟩

#print axioms restrict_graph
end E949.Enc
