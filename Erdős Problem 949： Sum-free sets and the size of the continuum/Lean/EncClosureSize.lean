import EncClosure
import CHClosure
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

private theorem small_image {κ A : M} {f : M → M} (hf : DefFn1 M f)
    (ha : CardLeM A κ) : CardLeM (imageM A hf) κ := by
  have hy : ∀ a : M, a ∈ₘ A → f a ∈ₘ imageM A hf :=
    fun a h => (mem_imageM hf).mpr ⟨a,h,rfl⟩
  apply cardLeM_trans _ ha
  apply cardLeM_of_surj (isFuncM_mkFuncM hf hy)
  intro y h
  obtain ⟨a,ha,rfl⟩ := (mem_imageM hf).mp h
  exact ⟨a,ha,appM_mkFuncM hf hy ha⟩

theorem finite_in_stage {F A : M} (hF : IsFuncM F (omegaM M) (ranM F))
    (inc : ∀ n : M, n ∈ₘ omegaM M → (F ⬝ₘ n) ⊆ₘ (F ⬝ₘ succOrdM n))
    (ha : A ∈ₘ finSubM (sUnionM (ranM F))) :
    ∃ n : M, n ∈ₘ omegaM M ∧ A ∈ₘ finSubM (F ⬝ₘ n) := by
  obtain ⟨sub,fin⟩ := mem_finSubM.mp ha
  obtain ⟨k,hk,eq⟩ := fin
  obtain ⟨f,hf⟩ := cardEqM_symm eq
  have defn := DefFn2.fix_left defFn2_appM f
  have range : ∀ i : M, i ∈ₘ k → f ⬝ₘ i ∈ₘ sUnionM (ranM F) :=
    fun i hi => sub _ (appM_mem hf.1.1 hi)
  obtain ⟨n,hn,ht⟩ := finite_subset_of_omegaM_chain hF inc hk (isFuncM_mkFuncM defn range)
  refine ⟨n,hn,mem_finSubM.mpr ⟨?_,k,hk,eq⟩⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := hf.2 z hz
  have h := appM_mem ht hi
  rwa [appM_mkFuncM defn range hi] at h

/-- The internal least set under finite rules does not exceed an infinite
cardinal bounding every output fibre. No external well-foundedness is needed. -/
theorem least_bound {κ U : M} {rule : M → M → Prop} (hκ : IsInfCardinalM κ)
    (hr : Def2 M rule)
    (small : ∀ A : M, A ∈ₘ finSubM U →
      CardLeM (sepM U (Def1.of_def2_left A hr)) κ) :
    CardLeM (sepM U (least_def U hr)) κ := by
  have triggered : Def2 M (fun H x => ∃ A : M, A ∈ₘ finSubM H ∧ rule A x) :=
    Def2.ex_of_def3 ((Def3.of_def2_02 fin_subset_def.swap).and (Def3.of_def2_12 hr.swap))
  let step : M → M := fun H => H ∪ₘ sepM U (Def1.of_def2_left H triggered)
  have hs : DefFn1 M step :=
    DefFn1.comp2 (f := fun H => H) Def2.eq (CHClosure.section_def triggered U) defFn2_unionM
  have bound : ∀ H : M, H ⊆ₘ U → CardLeM H κ → CardLeM (step H) κ := by
    intro H sub count
    have hf := CHClosure.section_def hr U
    have hi := small_image hf (cardLeM_finSubM hκ count)
    have hu : CardLeM (sUnionM (imageM (finSubM H) hf)) κ := by
      refine cardLeM_sUnion hκ hi ?_
      intro B hb
      obtain ⟨A,ha,rfl⟩ := (mem_imageM hf).mp hb
      obtain ⟨hA,fin⟩ := mem_finSubM.mp ha
      exact small A (mem_finSubM.mpr ⟨subM_trans hA sub,fin⟩)
    refine cardLeM_union hκ count (cardLeM_trans (cardLeM_of_subM ?_) hu)
    intro z hz
    obtain ⟨hu,A,hA,r⟩ := (mem_sepM _).mp hz
    exact mem_sUnionM.mpr ⟨_,(mem_imageM hf).mpr ⟨A,hA,rfl⟩,(mem_sepM _).mpr ⟨hu,r⟩⟩
  obtain ⟨F,hF,hzero,hnext⟩ := omega_rec (emptyM M) hs
  have stages : ∀ n : M, n ∈ₘ omegaM M →
      (F ⬝ₘ n) ⊆ₘ U ∧ CardLeM (F ⬝ₘ n) κ := by
    have pred : Def1 M (fun n => (F ⬝ₘ n) ⊆ₘ U ∧ CardLeM (F ⬝ₘ n) κ) :=
      Def1.comp_fn (DefFn2.fix_left defFn2_appM F)
        ((Def1.of_def2_right U def2_subM).and (Def1.of_def2_right κ def2_cardLeM))
    apply omegaM_ind pred
    · rw [hzero]
      exact ⟨fun x hx => (notMem_emptyM x hx).elim,
        cardLeM_of_subM (fun x hx => (notMem_emptyM x hx).elim)⟩
    · intro n hn ih
      rw [hnext n hn]
      refine ⟨?_,bound _ ih.1 ih.2⟩
      intro z hz
      rcases mem_unionM.mp hz with h | h
      · exact ih.1 z h
      · exact ((mem_sepM _).mp h).1
  have range : ∀ B : M, B ∈ₘ ranM F → ∃ n : M, n ∈ₘ omegaM M ∧ (F ⬝ₘ n) = B := by
    intro B hb
    obtain ⟨n,hn⟩ := mem_ranM.mp hb
    exact ⟨n,(opairM_mem_prodM.mp (hF.1 _ hn)).1,appM_eq_of_mem hF hn⟩
  have inc : ∀ n : M, n ∈ₘ omegaM M → (F ⬝ₘ n) ⊆ₘ (F ⬝ₘ succOrdM n) := by
    intro n hn
    rw [hnext n hn]
    exact fun _ h => mem_unionM.mpr (Or.inl h)
  have sub : sUnionM (ranM F) ⊆ₘ U := by
    intro z hz
    obtain ⟨B,hb,hz⟩ := mem_sUnionM.mp hz
    obtain ⟨n,hn,rfl⟩ := range B hb
    exact (stages n hn).1 z hz
  have closed : Closed U rule (sUnionM (ranM F)) := by
    intro A hA z hz hrule
    obtain ⟨n,hn,hsub⟩ := finite_in_stage hF inc hA
    refine mem_sUnionM.mpr ⟨_,appM_mem hF (mem_omegaM_succ hn),?_⟩
    rw [hnext n hn]
    exact mem_unionM.mpr (Or.inr ((mem_sepM _).mpr ⟨hz,A,hsub,hrule⟩))
  have size : CardLeM (sUnionM (ranM F)) κ := by
    refine cardLeM_sUnion hκ (cardLeM_trans (cardLeM_of_surj hF range) (cardLeM_of_subM hκ.2)) ?_
    intro B hb
    obtain ⟨n,hn,rfl⟩ := range B hb
    exact (stages n hn).2
  exact cardLeM_trans (cardLeM_of_subM fun x hx => ((mem_sepM _).mp hx).2.2 _ sub closed) size

theorem least_countable {U : M} {rule : M → M → Prop} (hr : Def2 M rule)
    (small : ∀ A : M, A ∈ₘ finSubM U →
      CardLeM (sepM U (Def1.of_def2_left A hr)) (omegaM M)) :
    CardLeM (sepM U (least_def U hr)) (omegaM M) :=
  least_bound ⟨omegaM_isCardinal,subM_refl _⟩ hr small

#print axioms least_bound
#print axioms least_countable
end E949.Enc
