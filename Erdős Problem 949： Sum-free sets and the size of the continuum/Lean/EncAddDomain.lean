import EncAddFinite
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder Classical
namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC] {ι : Type}
    {K E : M} {n : ℕ} {idx : ι → M} {r : ℚ → M} {v : M} {x : ι → ℚ}

theorem graph_domain (hv : members v = Graph idx r x) :
    members (domM v) = idx '' {i | x i ≠ 0} := by
  ext a
  change a ∈ₘ domM v ↔ _
  rw [mem_domM]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨i,hi,he⟩ := (Set.ext_iff.mp hv _).mp hb
    exact ⟨i,hi,(opairM_inj he).1.symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨r (x i),(Set.ext_iff.mp hv _).mpr ⟨i,hi,rfl⟩⟩

theorem domain_sub_iff (hv : members v = Graph idx r x) (E : M) :
    domM v ⊆ₘ E ↔ ∀ i, x i ≠ 0 → idx i ∈ₘ E := by
  change members (domM v) ⊆ members E ↔ _
  rw [graph_domain hv]
  exact Set.image_subset_iff

theorem vectors_domain (Q z : M) (sub : E ⊆ₘ K) :
    v ∈ₘ vectors E Q z ↔ v ∈ₘ vectors K Q z ∧ domM v ⊆ₘ E := by
  rw [mem_vectors,mem_vectors]
  constructor
  · rintro ⟨fin,s,func⟩
    refine ⟨⟨fin,?_,func⟩,?_⟩
    · intro p hp
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_prodM.mp (s _ hp)
      exact opairM_mem_prodM.mpr ⟨sub _ ha,hb⟩
    · intro a ha
      obtain ⟨b,hb⟩ := mem_domM.mp ha
      exact (opairM_mem_prodM.mp (s _ hb)).1
  · rintro ⟨⟨fin,s,func⟩,dom⟩
    refine ⟨fin,?_,func⟩
    intro p hp
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prodM.mp (s _ hp)
    exact opairM_mem_prodM.mpr ⟨dom a (mem_domM.mpr ⟨b,hp⟩),hb⟩

variable (F : CompleteOrderedFieldM M)

theorem member_space (wf : WellFounded (L_ZFC.Mem (M := M))) (hi : Function.Injective idx)
    (ki : Set.range idx = members K) (sub : E ⊆ₘ K) (u : ι →₀ ℚ) :
    encode idx (rat F) u ∈ₘ vectors E (ratSetM F) (rat F 0) ↔
      ∀ i, u i ≠ 0 → idx i ∈ₘ E := by
  rw [vectors_domain _ _ sub,domain_sub_iff (members_encode idx (rat F) u)]
  exact and_iff_right ((presentation F wf idx hi ki).mem u)

theorem encode_local_iff (hi : Function.Injective idx) (e : Fin n ≃ members E)
    (u : ι →₀ ℚ) (y : Syntax949.Space n) :
    encode idx (rat F) u = finiteEncode F e y ↔
      (∀ i, u i ≠ 0 → idx i ∈ₘ E) ∧
      (∀ i j, idx i = enumIdx e j → u i = y j) ∧
      (∀ j, y j ≠ 0 → enumIdx e j ∈ Set.range idx) := by
  constructor
  · intro h
    have a := members_encode idx (rat F) u
    have b := finiteGraph F e y
    rw [← h] at b
    refine ⟨?_,?_,?_⟩
    · apply (domain_sub_iff a E).mp
      exact (domain_sub_iff b E).mpr fun j _ => (e j).property
    · intro i j he
      apply rat_inj F
      rw [← read_graph hi a i,← read_graph (enum_inj e) b j,he]
    · intro j hj
      have ha : enumIdx e j ∈ members (domM (encode idx (rat F) u)) := by
        rw [graph_domain b]
        exact ⟨j,hj,rfl⟩
      rw [graph_domain a] at ha
      exact Set.image_subset_range _ _ ha
  · rintro ⟨s,agree,covered⟩
    apply extM
    intro p
    change p ∈ members (encode idx (rat F) u) ↔ p ∈ members (finiteEncode F e y)
    rw [Set.ext_iff.mp (members_encode idx (rat F) u) p,
      Set.ext_iff.mp (finiteGraph F e y) p]
    constructor
    · rintro ⟨i,hx,rfl⟩
      obtain ⟨j,hj⟩ := (Set.ext_iff.mp (enum_range e) _).mpr (s i hx)
      have eq := agree i j hj.symm
      exact ⟨j,eq ▸ hx,by rw [eq,hj]⟩
    · rintro ⟨j,hy,rfl⟩
      obtain ⟨i,hi'⟩ := covered j hy
      have eq := agree i j hi'
      exact ⟨i,eq.symm ▸ hy,by rw [eq,hi']⟩

#print axioms vectors_domain
#print axioms member_space
#print axioms encode_local_iff
end E949.Enc
