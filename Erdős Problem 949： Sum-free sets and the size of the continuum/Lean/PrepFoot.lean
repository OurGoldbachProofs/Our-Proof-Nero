import PrepLayerSlice
import CHRequests

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder

namespace E949.Layer

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

private theorem at_index : Def2 M (fun p z => sndM z ∈ₘ (p ⬝ₘ fstM z)) := by
  have relation : Def2 M (fun z A => sndM z ∈ₘ A) :=
    (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_sndM).and
      (Def3.of_def2_12 Def2.mem.swap))).iff_of_equiv fun z A => by simp
  have h4 : Definable M (fun xs : Fin 4 → M =>
      fstM (xs 1) = xs 3 ∧ (xs 0 ⬝ₘ xs 3) = xs 2) :=
    (Definable.reindex (g := (![1,3] : Fin 2 → Fin 4)) defFn1_fstM).and
      (Definable.reindex (g := (![0,3,2] : Fin 3 → Fin 4)) defFn2_appM)
  have app : Def3 M (fun p z A => (p ⬝ₘ fstM z) = A) :=
    (Definable.ex h4).iff_of_equiv fun xs => by
      constructor
      · rintro ⟨i,hi,h⟩
        change fstM (xs 1) = i at hi
        change (xs 0 ⬝ₘ i) = xs 2 at h
        rw [← hi] at h
        exact h
      · intro h
        exact ⟨fstM (xs 1),rfl,h⟩
  exact (Def2.ex_of_def3 (app.and (Def3.of_def2_12 relation))).iff_of_equiv
    fun p z => by simp

private noncomputable def indexed (I p : M) : M :=
  sepM (I ×ₘ sUnionM (ranM p)) (Def1.of_def2_left p at_index)

private theorem indexed_def (I : M) : DefFn1 M (indexed I) := by
  have base : DefFn1 M (fun p => I ×ₘ sUnionM (ranM p)) :=
    CHStage.product_def (DefFn1.const I) (defFn1_ranM.comp defFn1_sUnionM)
  apply CHStage.defined_set
  exact ((CH.family_mem_def base).and at_index).iff_of_equiv
    fun _ _ => (mem_sepM _).symm

private noncomputable def transposeTriple (z : M) : M :=
  opairM (opairM (fstM z) (fstM (sndM z))) (sndM (sndM z))

private theorem transpose_def : DefFn1 M (transposeTriple (M := M)) :=
  DefFn1.comp2 (DefFn1.comp2 defFn1_fstM (defFn1_sndM.comp defFn1_fstM)
    defFn2_opairM) (defFn1_sndM.comp defFn1_sndM) defFn2_opairM

/-- Flatten the slice, with ordered pair (level, coordinate) as the key. -/
noncomputable def graph (I p : M) : M := imageM (indexed I p) transpose_def

noncomputable def foot (I p : M) : M := domM (graph I p)

theorem graph_def (I : M) : DefFn1 M (graph I) :=
  (indexed_def I).comp (CHStage.image_def transpose_def)

theorem foot_def (I : M) : DefFn1 M (foot I) :=
  (graph_def I).comp defFn1_domM

variable {D θ I p μ : M}

theorem graph_iff (hc : IsSliceCond D θ I p) {z : M} :
    z ∈ₘ graph I p ↔ ∃ i d v : M, i ∈ₘ I ∧ opairM d v ∈ₘ (p ⬝ₘ i) ∧
      z = opairM (opairM i d) v := by
  unfold graph
  rw [mem_imageM]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨hp,he⟩ := (mem_sepM _).mp ha
    obtain ⟨i,hi,t,_,rfl⟩ := mem_prodM.mp hp
    simp only [fstM_opairM,sndM_opairM] at he
    obtain ⟨d,_,v,_,rfl⟩ := mem_prodM.mp ((hc.2 i hi).1.1 _ he)
    exact ⟨i,d,v,hi,he,by simp only [transposeTriple,fstM_opairM,sndM_opairM]⟩
  · rintro ⟨i,d,v,hi,he,rfl⟩
    refine ⟨opairM i (opairM d v),?_,by simp only [transposeTriple,fstM_opairM,sndM_opairM]⟩
    exact (mem_sepM _).mpr ⟨opairM_mem_prodM.mpr
      ⟨hi,mem_sUnionM.mpr ⟨_,mem_ranM.mpr ⟨i,opairM_appM_mem hc.1 hi⟩,he⟩⟩,
      by simpa only [fstM_opairM,sndM_opairM] using he⟩

theorem graph_mem (hc : IsSliceCond D θ I p) {i d v : M} :
    opairM (opairM i d) v ∈ₘ graph I p ↔ i ∈ₘ I ∧ opairM d v ∈ₘ (p ⬝ₘ i) := by
  rw [graph_iff hc]
  constructor
  · rintro ⟨j,e,w,hj,hw,eq⟩
    obtain ⟨h,rfl⟩ := opairM_inj eq
    obtain ⟨rfl,rfl⟩ := opairM_inj h
    exact ⟨hj,hw⟩
  · exact fun h => ⟨i,d,v,h.1,h.2,rfl⟩

theorem graph_sub (hc : IsSliceCond D θ I p) (sub : ∀ i, i ∈ₘ I → (θ ⬝ₘ i) ⊆ₘ μ) :
    graph I p ⊆ₘ ((I ×ₘ D) ×ₘ μ) := by
  intro z hz
  obtain ⟨i,d,v,hi,h,rfl⟩ := (graph_iff hc).mp hz
  obtain ⟨hd,hv⟩ := opairM_mem_prodM.mp ((hc.2 i hi).1.1 _ h)
  exact opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hi,(hc.2 i hi).2.1 d hd⟩,
    sub i hi v hv⟩

theorem foot_sub (hc : IsSliceCond D θ I p) : foot I p ⊆ₘ (I ×ₘ D) := by
  intro z hz
  obtain ⟨v,hv⟩ := mem_domM.mp hz
  obtain ⟨i,d,u,hi,h,eq⟩ := (graph_iff hc).mp hv
  rw [(opairM_inj eq).1]
  exact opairM_mem_prodM.mpr ⟨hi,(hc.2 i hi).2.1 d (mem_domM.mpr ⟨u,h⟩)⟩

theorem graph_bound (hc : IsSliceCond D θ I p) (hμ : IsInfCardinalM μ)
    (cnt : CardLeM I μ) (small : ∀ i, i ∈ₘ I → CardLeM (θ ⬝ₘ i) μ) :
    CardLeM (graph I p) μ := by
  have rows : CardLeM (sUnionM (ranM p)) μ := by
    refine cardLeM_sUnion hμ (CHStage.range_bound hc.1 cnt) ?_
    intro A ha
    obtain ⟨i,hi,rfl⟩ := (CHStage.range_iff hc.1).mp ha
    have h := hc.2 i hi
    exact cardLeM_trans (cardLeM_of_subM h.1.1)
      (cardLeM_prod hμ (cardLeM_trans h.2.2.1 (small i hi)) (small i hi))
  exact CHStage.image_bound transpose_def
    (cardLeM_trans (cardLeM_of_subM (sepM_sub _)) (cardLeM_prod hμ cnt rows))

theorem foot_bound (hc : IsSliceCond D θ I p) (hμ : IsInfCardinalM μ)
    (cnt : CardLeM I μ) (small : ∀ i, i ∈ₘ I → CardLeM (θ ⬝ₘ i) μ) :
    CardLeM (foot I p) μ := by
  refine cardLeM_trans (cardLeM_of_subM ?_)
    (CHStage.image_bound defFn1_fstM (graph_bound hc hμ cnt small))
  intro z hz
  obtain ⟨v,hv⟩ := mem_domM.mp hz
  exact (mem_imageM _).mpr ⟨_,hv,fstM_opairM z v⟩

theorem graph_fn (hc : IsSliceCond D θ I p) (sub : ∀ i, i ∈ₘ I → (θ ⬝ₘ i) ⊆ₘ μ) :
    IsFuncM (graph I p) (foot I p) μ := by
  constructor
  · intro z hz
    obtain ⟨a,_,v,hv,rfl⟩ := mem_prodM.mp (graph_sub hc sub z hz)
    exact opairM_mem_prodM.mpr ⟨mem_domM.mpr ⟨v,hz⟩,hv⟩
  · intro a ha
    obtain ⟨v,hv⟩ := mem_domM.mp ha
    obtain ⟨i,d,w,hi,hw,he⟩ := (graph_iff hc).mp hv
    obtain ⟨rfl,rfl⟩ := opairM_inj he
    have h := (hc.2 i hi).1
    refine ⟨v,(opairM_mem_prodM.mp (graph_sub hc sub _ hv)).2,hv,?_⟩
    intro v' hv'
    have hd := (graph_mem hc).mp hv'
    exact (appM_eq_of_mem h hd.2).symm.trans (appM_eq_of_mem h hw)

#print axioms graph_fn
#print axioms graph_bound
#print axioms foot_bound
end E949.Layer
