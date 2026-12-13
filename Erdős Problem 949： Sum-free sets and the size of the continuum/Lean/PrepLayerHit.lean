import PrepLayerUnion
import PrepLayerAssign
import PrepProduct
open FirstOrder FirstOrder.Language Erdos1127
open scoped FirstOrder
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
namespace E949.Layer
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
noncomputable def endpoints (i p : M) :=
  domM (domM (sndM p ⬝ₘ i)) ∪ₘ ranM (domM (sndM p ⬝ₘ i))

theorem endpoints_def (i : M) : DefFn1 M (endpoints i) := by
  have d := DefFn1.comp (DefFn1.comp defFn1_sndM (DefFn2.fix_right defFn2_appM i)) defFn1_domM
  unfold endpoints
  exact DefFn1.comp2 (DefFn1.comp d defFn1_domM) (DefFn1.comp d defFn1_ranM) defFn2_unionM

variable (P : ForcingPoset M) (K : M) {θ I : M} (hθ : regularOn θ I)
local notation "ℙ" => prodPoset P (slicePoset (K ×ₘ K) hθ)

theorem endpoints_lt {i p : M} (hi : i ∈ₘ I) (hp : p ∈ₘ (ℙ).P) :
    CardLtM (endpoints i p) (θ ⬝ₘ i) := by
  obtain ⟨a,_,b,hb,rfl⟩ := mem_prodM.mp hp
  have c := ((mem_slicePoset_iff _ hθ).mp hb).2 i hi
  unfold endpoints
  rw [sndM_opairM]
  let F := fun z : M => insertM (fstM z) (insertM (sndM z) (emptyM M))
  have d : DefFn1 M F :=
    DefFn1.comp2 defFn1_fstM (DefFn1.comp2 defFn1_sndM (DefFn1.const _) defFn2_insertM) defFn2_insertM
  have lt := cardLtM_of_le_cardLtM (hθ i hi).1
    (cardLeM_imageM d fun _ => mem_imageM d) c.2.2
  have bound := cardLtM_sUnion_of_regular (hθ i hi) lt (by
    intro X hX
    obtain ⟨x,_,rfl⟩ := (mem_imageM d).mp hX
    rw [← cardM_lt_iff,cardM_eq_self (hθ i hi).1.1]
    exact (hθ i hi).1.2 _ (isFiniteM_iff_cardM_mem_omegaM.mp
      (isFiniteM_insert (isFiniteM_insert isFiniteM_empty))))
  refine cardLtM_of_le_cardLtM (hθ i hi).1 (cardLeM_of_subM ?_) bound
  intro x hx
  rcases mem_unionM.mp hx with l|r
  · obtain ⟨y,hy⟩ := mem_domM.mp l
    exact mem_sUnionM.mpr ⟨_,(mem_imageM d).mpr ⟨_,hy,rfl⟩,
      mem_insertM.mpr (Or.inl (fstM_opairM _ _).symm)⟩
  · obtain ⟨y,hy⟩ := mem_ranM.mp r
    exact mem_sUnionM.mpr ⟨_,(mem_imageM d).mpr ⟨_,hy,rfl⟩,
      mem_insertM.mpr (Or.inr (mem_insertM.mpr (Or.inl (sndM_opairM _ _).symm)))⟩

theorem hit (seq : IsFuncM θ (domM θ) (ranM θ)) {i p q A B v : M}
    (hi : i ∈ₘ I) (hi' : i ∈ₘ domM θ) (hp : p ∈ₘ (ℙ).P) (hq : q ∈ₘ (ℙ).P)
    (hc : Forcing.compat ℙ p q)
    (subA : A ⊆ₘ K) (subB : B ⊆ₘ K) (finA : IsFiniteM A) (finB : IsFiniteM B)
    (_disj : ∀ x, x ∈ₘ A → ¬ x ∈ₘ B)
    (avoidP : ∀ y, y ∈ₘ B → ¬ y ∈ₘ endpoints i p)
    (avoidQ : ∀ x, x ∈ₘ A → ¬ x ∈ₘ endpoints i q)
    (hv : v ∈ₘ (θ ⬝ₘ i)) :
    ∃ r, r ∈ₘ (ℙ).P ∧ ple ℙ r p ∧ ple ℙ r q ∧ ∀ x, x ∈ₘ A → ∀ y, y ∈ₘ B →
      opairM (opairM x y) v ∈ₘ (sndM r ⬝ₘ i) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_prodM.mp hp
  obtain ⟨c,hh,d,hd,rfl⟩ := mem_prodM.mp hq
  obtain ⟨r,hr,rp,rq⟩ := hc
  obtain ⟨u,hu,t,ht,rfl⟩ := mem_prodM.mp hr
  rw [ple_prodPoset_iff] at rp rq
  have bt := (ple_slicePoset_iff _ hθ ht hb).mp rp.2
  have dt := (ple_slicePoset_iff _ hθ ht hd).mp rq.2
  obtain ⟨w,hw,wb,wd,we⟩ := slice_union _ hθ hb hd (by
    intro j hj z hz hz'
    have f := (((mem_slicePoset_iff _ hθ).mp ht).2 j hj).1
    have fb := (((mem_slicePoset_iff _ hθ).mp hb).2 j hj).1
    have fd := (((mem_slicePoset_iff _ hθ).mp hd).2 j hj).1
    exact (appM_eq_of_mem f (bt j hj _ (opairM_appM_mem fb hz))).symm.trans
      (appM_eq_of_mem f (dt j hj _ (opairM_appM_mem fd hz'))))
  have sub : (A ×ₘ B) ⊆ₘ (K ×ₘ K) := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prodM.mp hz
    exact opairM_mem_prodM.mpr ⟨subA _ hx, subB _ hy⟩
  have small : CardLtM (A ×ₘ B) (θ ⬝ₘ i) := by
    rw [← cardM_lt_iff,cardM_eq_self (hθ i hi).1.1]
    exact (hθ i hi).1.2 _ (isFiniteM_iff_cardM_mem_omegaM.mp (isFiniteM_prod finA finB))
  simp only [endpoints,sndM_opairM] at avoidP avoidQ
  obtain ⟨l,hl,lw,vals,_⟩ := assign_layer _ hθ seq hi hi' hw sub small (by
    intro z hz h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prodM.mp hz
    obtain ⟨b',h'⟩ := mem_domM.mp h
    rw [we i hi] at h'
    rcases mem_unionM.mp h' with n|n
    · exact avoidP y hy (mem_unionM.mpr (Or.inr (mem_ranM.mpr ⟨x,mem_domM.mpr ⟨_,n⟩⟩)))
    · exact avoidQ x hx (mem_unionM.mpr (Or.inl (mem_domM.mpr ⟨y,mem_domM.mpr ⟨_,n⟩⟩)))) hv
  refine ⟨opairM u l,opairM_mem_prodM.mpr ⟨hu,hl⟩,
    ple_prodPoset_iff.mpr ⟨rp.1,ple_trans _ lw wb⟩,
    ple_prodPoset_iff.mpr ⟨rq.1,ple_trans _ lw wd⟩,?_⟩
  intro x hx y hy
  rw [sndM_opairM]
  exact vals _ (opairM_mem_prodM.mpr ⟨hx,hy⟩)
#print axioms hit
#print axioms endpoints_lt
end E949.Layer

