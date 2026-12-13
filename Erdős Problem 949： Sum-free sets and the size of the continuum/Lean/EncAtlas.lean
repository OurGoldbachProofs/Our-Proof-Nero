import EncAddFinite
import EncVectorCard
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal Erdos1127.Constructible
open scoped FirstOrder
namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem def_vector_family (Q z : M) : Def2 M (fun K v => VectorM K Q z v) := by
  have hall : Def3 M (fun v a b => ∀ c : M, opairM a c ∈ₘ v → b = c) := by
    have h : Definable M (fun t : Fin 4 → M => opairM (t 1) (t 3) ∈ₘ t 0 → t 2 = t 3) :=
      (Definable.iff_of_equiv (fun _ => by simp)
        (Definable.reindex (g := (![0,1,3] : Fin 3 → Fin 4)) def3_mem_opairM)).imp
          (Definable.eq 2 3)
    exact (Definable.all h).iff_of_equiv fun t => forall_congr' fun c => by simp [Fin.snoc]; rfl
  have shape := Def1.all_of_def2 (Def2.all_of_def3 (def3_mem_opairM.imp
    ((Def3.of_def1_2 (Def1.eq_const z).not).and hall)))
  have sub : Def2 M (fun K v => v ⊆ₘ (K ×ₘ Q)) := by
    have h := Def2.ex_of_def3 ((Def3.of_def2_02 (DefFn2.fix_right defFn2_prodM Q)).and
      (Def3.of_def2_12 def2_subM))
    exact h.iff_of_equiv fun K v => by simp
  exact (Def2.of_def1_right def1_isFiniteM).and (sub.and (Def2.of_def1_right shape))

theorem def_vectors (Q z : M) : DefFn1 M (fun K => vectors K Q z) := by
  have h := Def2.all_of_def3 ((Def3.of_def2_02 (def_vector_family Q z)).iff
    (Def3.of_def2_12 Def2.mem.swap))
  apply h.iff_of_equiv
  intro K D
  constructor
  · intro he
    exact extM fun v => mem_vectors.trans (he v)
  · rintro rfl v
    exact mem_vectors.symm

noncomputable def atlas (K Q z : M) : M :=
  imageM (finSubM K) (def_vectors Q z)

theorem mem_atlas {K Q z D : M} :
    D ∈ₘ atlas K Q z ↔ ∃ E : M, E ⊆ₘ K ∧ IsFiniteM E ∧ vectors E Q z = D := by
  rw [atlas,mem_imageM]
  simp only [mem_finSubM,and_assoc]

variable (F : CompleteOrderedFieldM M)
    (wf : WellFounded (L_ZFC.Mem (M := M))) {K D : M}

include wf in
theorem atlas_present (hD : D ∈ₘ atlas K (ratSetM F) (rat F 0)) :
    ∃ n : ℕ, ∃ A : Iso.Presentation M (Syntax949.Space n), A.U = D ∧
      A.add = vectorAdd K (ratSetM F) (rat F 0) (def_ratAdd F) := by
  obtain ⟨E,sub,fin,rfl⟩ := mem_atlas.mp hD
  let _ : Fintype (members E) := ((finite_absolute wf E).mp fin).fintype
  exact ⟨_,finitePresentation F wf (Fintype.equivFin (members E)).symm sub,rfl,rfl⟩

include wf in
theorem atlas_all (hK : IsInfiniteM K) (n : ℕ) :
    ∃ A : Iso.Presentation M (Syntax949.Space n), A.U ∈ₘ atlas K (ratSetM F) (rat F 0) ∧
      A.add = vectorAdd K (ratSetM F) (rat F 0) (def_ratAdd F) := by
  have hinf : (members K).Infinite := fun fin => hK ((finite_absolute wf K).mpr fin)
  let _ : Infinite (members K) := hinf.to_subtype
  let f : Fin n → M := fun i => (Infinite.natEmbedding (members K) i.val).val
  have inj : Function.Injective f := fun _ _ h =>
    Fin.ext ((Infinite.natEmbedding (members K)).injective (Subtype.ext h))
  obtain ⟨E,hE,he⟩ := finite_realize (Set.finite_range f)
  have sub : E ⊆ₘ K := by
    intro a ha
    change a ∈ members E at ha
    rw [he] at ha
    obtain ⟨i,rfl⟩ := ha
    exact (Infinite.natEmbedding (members K) i.val).property
  let e : Fin n ≃ members E := by
    rw [he]
    exact Equiv.ofInjective f inj
  exact ⟨finitePresentation F wf e sub,mem_atlas.mpr ⟨E,sub,hE,rfl⟩,rfl⟩

theorem atlas_bound {κ Q z : M} (hk : IsInfCardinalM κ) (h : CardLeM K κ) :
    CardLeM (atlas K Q z) κ :=
  cardLeM_trans (cardLeM_imageM _ (def_vectors Q z)) (cardLeM_finSubM hk h)

theorem atlas_countable (Q z : M) : CardLeM (atlas (omegaM M) Q z) (omegaM M) :=
  atlas_bound ⟨omegaM_isCardinal,subM_refl _⟩ (cardLeM_of_subM (subM_refl _))

theorem atlas_element_countable (hD : D ∈ₘ atlas K (ratSetM F) (rat F 0)) :
    CardLeM D (omegaM M) := by
  obtain ⟨E,_,hE,rfl⟩ := mem_atlas.mp hD
  apply vectors_countable
  obtain ⟨n,hn,he⟩ := hE
  exact cardLeM_trans (cardLeM_of_cardEqM he) (cardLeM_of_subM (omegaM_isOrdinal.1 n hn))

#print axioms atlas_present
#print axioms atlas_all
#print axioms atlas_countable
#print axioms atlas_element_countable
end E949.Enc
