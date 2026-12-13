import EncVector
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    {ι : Type} {idx : ι → M} {rat : ℚ → M}

theorem defVectorM (K Q z : M) : Def1 M (VectorM K Q z) := by
  have hall : Def3 M (fun v a b => ∀ c : M, opairM a c ∈ₘ v → b = c) := by
    have h : Definable M (fun t : Fin 4 → M => opairM (t 1) (t 3) ∈ₘ t 0 → t 2 = t 3) :=
      (Definable.iff_of_equiv (fun _ => by simp)
        (Definable.reindex (g := (![0,1,3] : Fin 3 → Fin 4)) def3_mem_opairM)).imp
          (Definable.eq 2 3)
    exact (Definable.all h).iff_of_equiv fun t => forall_congr' fun c => by simp [Fin.snoc]; rfl
  exact def1_isFiniteM.and ((Def1.of_def2_right (K ×ₘ Q) def2_subM).and
    (Def1.all_of_def2 (Def2.all_of_def3 (def3_mem_opairM.imp
      ((Def3.of_def1_2 (Def1.eq_const z).not).and hall)))))

noncomputable def vectors (K Q z : M) := sepM (finSubM (K ×ₘ Q)) (defVectorM K Q z)

theorem mem_vectors {K Q z v : M} : v ∈ₘ vectors K Q z ↔ VectorM K Q z v := by
  rw [vectors,mem_sepM]
  exact ⟨fun h => h.2,fun h => ⟨mem_finSubM.mpr ⟨h.2.1,h.1⟩,h⟩⟩

variable {K Q : M}

theorem vector_of_graph (hi : Function.Injective idx) (hr : Function.Injective rat)
    (ki : Set.range idx = members K) (qr : Set.range rat = members Q)
    {x : ι → ℚ} (hx : {i | x i ≠ 0}.Finite)
    {v : M} (hv : members v = Graph idx rat x) : VectorM K Q (rat 0) v := by
  obtain ⟨w,hw,hwe⟩ := finite_realize (finite_graph idx rat hx)
  have we := graph_unique idx rat hwe hv
  refine ⟨we ▸ hw,?_,?_⟩
  · intro p hp
    change p ∈ members v at hp
    rw [hv] at hp
    obtain ⟨i,hix,rfl⟩ := hp
    apply opairM_mem_prodM.mpr
    change idx i ∈ members K ∧ rat (x i) ∈ members Q
    rw [← ki,← qr]
    exact ⟨⟨i,rfl⟩,⟨_,rfl⟩⟩
  · intro a b hab
    change opairM a b ∈ members v at hab
    rw [hv] at hab
    obtain ⟨i,hix,he⟩ := hab
    obtain ⟨rfl,rfl⟩ := opairM_inj he
    refine ⟨fun he => hix (hr he),?_⟩
    intro c hc
    change opairM (idx i) c ∈ members v at hc
    rw [hv] at hc
    obtain ⟨j,_,hj⟩ := hc
    obtain ⟨h1,h2⟩ := opairM_inj hj
    rw [hi h1,h2]

theorem graph_of_vector (wf : WellFounded (L_ZFC.Mem (M := M)))
    (hi : Function.Injective idx) (hr : Function.Injective rat)
    (ki : Set.range idx = members K) (qr : Set.range rat = members Q)
    {v : M} (hv : VectorM K Q (rat 0) v) :
    ∃ x : ι → ℚ, {i | x i ≠ 0}.Finite ∧ members v = Graph idx rat x := by
  classical
  have pick : ∀ i, ∃ r : ℚ, (r ≠ 0 → opairM (idx i) (rat r) ∈ₘ v) ∧
      (∀ q : ℚ, opairM (idx i) (rat q) ∈ₘ v → q = r) := by
    intro i
    by_cases h : ∃ q : ℚ, opairM (idx i) (rat q) ∈ₘ v
    · obtain ⟨r,he⟩ := h
      exact ⟨r,fun _ => he,fun q hq => hr ((hv.2.2 _ _ hq).2 _ he)⟩
    · exact ⟨0,fun h0 => (h0 rfl).elim,fun q hq => (h ⟨q,hq⟩).elim⟩
  choose x hx using pick
  refine ⟨x,?_,?_⟩
  · let f := fun i => opairM (idx i) (rat (x i))
    have inj : Function.Injective f := fun _ _ e => hi (opairM_inj e).1
    exact (((finite_absolute wf v).mp hv.1).preimage inj.injOn).subset
      fun i h => (hx i).1 h
  · ext p
    constructor
    · intro hp
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_prodM.mp (hv.2.1 p hp)
      change a ∈ members K at ha
      change b ∈ members Q at hb
      rw [← ki] at ha
      rw [← qr] at hb
      obtain ⟨i,rfl⟩ := ha
      obtain ⟨q,rfl⟩ := hb
      have e := (hx i).2 q hp
      refine ⟨i,?_,?_⟩
      · exact fun h => (hv.2.2 _ _ hp).1 (congrArg rat (e.trans h))
      · rw [e]
    · rintro ⟨i,hix,rfl⟩
      exact (hx i).1 hix

theorem vectors_iff (wf : WellFounded (L_ZFC.Mem (M := M)))
    (hi : Function.Injective idx) (hr : Function.Injective rat)
    (ki : Set.range idx = members K) (qr : Set.range rat = members Q)
    (v : M) :
    v ∈ₘ vectors K Q (rat 0) ↔ ∃ x : ι →₀ ℚ, encode idx rat x = v := by
  rw [mem_vectors]
  constructor
  · intro hv
    obtain ⟨x,hx,h⟩ := graph_of_vector wf hi hr ki qr hv
    let f := Finsupp.ofSupportFinite x hx
    exact ⟨f,graph_unique idx rat (members_encode idx rat f) h⟩
  · rintro ⟨x,rfl⟩
    exact vector_of_graph hi hr ki qr
      (x.support.finite_toSet.subset (fun i h => Finsupp.mem_support_iff.mpr h))
      (members_encode idx rat x)

#print axioms vectors_iff
end E949.Enc
