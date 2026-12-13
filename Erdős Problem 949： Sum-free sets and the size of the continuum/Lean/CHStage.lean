import CHSelect
import CHClosure

/-! Internal closure by a successor-cardinal recursion.

The step need not be monotone: every small subset of the final set is contained
in some input H to the step, and all outputs generated on H are in the final
set. For the rank argument, H can therefore be used to answer all requests
whose parameter sets have size at most μ. -/

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder

namespace E949.CHStage

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem image_bound {A κ : M} {f : M → M} (hf : DefFn1 M f)
    (ha : CardLeM A κ) : CardLeM (imageM A hf) κ := by
  have hy : ∀ a : M, a ∈ₘ A → f a ∈ₘ imageM A hf :=
    fun a h => (mem_imageM hf).mpr ⟨a,h,rfl⟩
  apply cardLeM_trans _ ha
  apply cardLeM_of_surj (isFuncM_mkFuncM hf hy)
  intro y h
  obtain ⟨a,ha,rfl⟩ := (mem_imageM hf).mp h
  exact ⟨a,ha,appM_mkFuncM hf hy ha⟩

theorem range_iff {F A B : M} (hf : IsFuncM F A B) {Y : M} :
    Y ∈ₘ ranM F ↔ ∃ i : M, i ∈ₘ A ∧ (F ⬝ₘ i) = Y := by
  constructor
  · intro hy
    obtain ⟨i,hi⟩ := mem_ranM.mp hy
    exact ⟨i,(opairM_mem_prodM.mp (hf.1 _ hi)).1,appM_eq_of_mem hf hi⟩
  · rintro ⟨i,hi,rfl⟩
    exact mem_ranM.mpr ⟨i,opairM_appM_mem hf hi⟩

theorem range_bound {F A B κ : M} (hf : IsFuncM F A B) (ha : CardLeM A κ) :
    CardLeM (ranM F) κ := by
  have he : ranM F = imageM A (DefFn2.fix_left defFn2_appM F) :=
    extM fun _ => (range_iff hf).trans (mem_imageM _).symm
  rw [he]
  exact image_bound _ ha

theorem bounded {μ S : M} (hμ : IsInfCardinalM μ) (sub : S ⊆ₘ succCardM μ)
    (small : CardLeM S μ) : ∃ α : M, α ∈ₘ succCardM μ ∧ S ⊆ₘ α := by
  have hs := succCardM_spec hμ.1
  by_contra hn
  apply not_cardLeM_of_ord_lt hs.1 hs.2.2.1
  apply cardLeM_trans _ small
  apply cardLeM_of_cardEqM
  apply cardEqM_symm
  refine cofinal_succCardM_cardEq hμ sub ?_
  intro α hα
  by_contra no
  apply hn
  refine ⟨α,hα,?_⟩
  intro β hb
  rcases ord_trichotomy (isOrdinalM_mem hs.1.1 hα) (isOrdinalM_mem hs.1.1 (sub β hb))
    with h|h|h
  · exact (no ⟨β,hb,(isOrdinalM_mem hs.1.1 (sub β hb)).1 α h⟩).elim
  · exact (no ⟨β,hb,h ▸ subM_refl _⟩).elim
  · exact h

theorem bounded_stage {μ F B : M} (hμ : IsInfCardinalM μ)
    (hf : IsFuncM F (succCardM μ) (ranM F))
    (sub : B ⊆ₘ sUnionM (ranM F)) (small : CardLeM B μ) :
    ∃ α : M, α ∈ₘ succCardM μ ∧ B ⊆ₘ sUnionM (ranM (restrictM F α)) := by
  have hrel : Def2 M (fun x i => x ∈ₘ (F ⬝ₘ i)) :=
    (CH.family_mem_def (DefFn2.fix_left defFn2_appM F)).swap
  have total : ∀ x, x ∈ₘ B → ∃ i : M, i ∈ₘ succCardM μ ∧ x ∈ₘ (F ⬝ₘ i) := by
    intro x hx
    obtain ⟨Y,hy,hxy⟩ := mem_sUnionM.mp (sub x hx)
    obtain ⟨i,hi,rfl⟩ := (range_iff hf).mp hy
    exact ⟨i,hi,hxy⟩
  obtain ⟨stage,defStage,hstage⟩ := CH.select_internal B (succCardM μ) hrel total
  have hsub : imageM B defStage ⊆ₘ succCardM μ := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := (mem_imageM defStage).mp hi
    exact (hstage x hx).1
  obtain ⟨α,hα,ha⟩ := bounded hμ hsub (image_bound defStage small)
  refine ⟨α,hα,?_⟩
  intro x hx
  have hi := ha (stage x) ((mem_imageM defStage).mpr ⟨x,hx,rfl⟩)
  exact mem_sUnionM.mpr ⟨F ⬝ₘ stage x,mem_ranM.mpr ⟨stage x,mem_restrictM.mpr
    ⟨opairM_appM_mem hf (hstage x hx).1,stage x,hi,_,rfl⟩⟩,(hstage x hx).2⟩

theorem close {μ κ R X : M} (hμ : IsInfCardinalM μ) (hκ : IsInfCardinalM κ)
    (large : CardLeM (succCardM μ) κ) (sub : X ⊆ₘ R) (seed : CardLeM X κ)
    {step : M → M} (defStep : DefFn1 M step)
    (capacity : ∀ H : M, H ⊆ₘ R → CardLeM H κ → step H ⊆ₘ R ∧ CardLeM (step H) κ) :
    ∃ W : M, X ⊆ₘ W ∧ W ⊆ₘ R ∧ CardLeM W κ ∧
      ∀ B : M, B ⊆ₘ W → CardLeM B μ →
        ∃ H : M, B ⊆ₘ H ∧ H ⊆ₘ W ∧ step H ⊆ₘ W := by
  let input : M → M := fun f => X ∪ₘ sUnionM (ranM f)
  have hinput : DefFn1 M input :=
    (defFn1_ranM.comp defFn1_sUnionM).comp (DefFn2.fix_left defFn2_unionM X)
  have ho := (succCardM_spec hμ.1).1.1
  obtain ⟨F,_,hf,hstep⟩ := transfinite_rec (hinput.comp defStep) (succCardM μ) ho
  have bounds : ∀ α : M, α ⊆ₘ succCardM μ →
      (∀ β : M, β ∈ₘ α → (F ⬝ₘ β) ⊆ₘ R ∧ CardLeM (F ⬝ₘ β) κ) →
      input (restrictM F α) ⊆ₘ R ∧ CardLeM (input (restrictM F α)) κ := by
    intro α hα ih
    have hr := isFuncM_restrict hf hα
    have each : ∀ A : M, A ∈ₘ ranM (restrictM F α) → A ⊆ₘ R ∧ CardLeM A κ := by
      intro A ha
      obtain ⟨β,hb,rfl⟩ := (range_iff hr).mp ha
      rw [appM_restrict hf hα hb]
      exact ih β hb
    constructor
    · intro z hz
      rcases mem_unionM.mp hz with hx|hu
      · exact sub z hx
      obtain ⟨A,ha,hz⟩ := mem_sUnionM.mp hu
      exact (each A ha).1 z hz
    · exact cardLeM_union hκ seed (cardLeM_sUnion hκ
        (range_bound hr (cardLeM_trans (cardLeM_of_subM hα) large)) (fun A ha => (each A ha).2))
  have all : ∀ α : M, α ∈ₘ succCardM μ → (F ⬝ₘ α) ⊆ₘ R ∧ CardLeM (F ⬝ₘ α) κ := by
    have pred : Def1 M (fun α => α ∈ₘ succCardM μ →
        (F ⬝ₘ α) ⊆ₘ R ∧ CardLeM (F ⬝ₘ α) κ) :=
      (Def1.mem_const _).imp (Def1.comp_fn (DefFn2.fix_left defFn2_appM F)
        ((Def1.of_def2_right R def2_subM).and (Def1.of_def2_right κ def2_cardLeM)))
    intro α hα
    refine ord_ind pred (fun i _ ih hi => ?_) α (isOrdinalM_mem ho hα) hα
    have prior := bounds i (ho.1 i hi) (fun j hj => ih j hj (ho.1 i hi j hj))
    rw [hstep i hi]
    exact capacity _ prior.1 prior.2
  have each : ∀ A : M, A ∈ₘ ranM F → A ⊆ₘ R ∧ CardLeM A κ := by
    intro A ha
    obtain ⟨α,hα,rfl⟩ := (range_iff hf).mp ha
    exact all α hα
  refine ⟨input F,fun _ hx => mem_unionM.mpr (.inl hx),?_,
    cardLeM_union hκ seed (cardLeM_sUnion hκ (range_bound hf large) (fun A ha => (each A ha).2)),?_⟩
  · intro z hz
    rcases mem_unionM.mp hz with hx | hu
    · exact sub z hx
    obtain ⟨A,ha,hz⟩ := mem_sUnionM.mp hu
    exact (each A ha).1 z hz
  · intro B hb small
    have hcut : B ⊆ₘ input F := hb
    have hsub : (B ∩ₘ sUnionM (ranM F)) ⊆ₘ sUnionM (ranM F) :=
      fun _ h => (mem_interM.mp h).2
    obtain ⟨α,hα,bound⟩ := bounded_stage hμ hf hsub
      (cardLeM_trans (cardLeM_of_subM (fun _ h => (mem_interM.mp h).1)) small)
    refine ⟨input (restrictM F α),?_,?_,?_⟩
    · intro z hz
      rcases mem_unionM.mp (hcut z hz) with hx|hu
      · exact mem_unionM.mpr (.inl hx)
      · exact mem_unionM.mpr (.inr (bound z (mem_interM.mpr ⟨hz,hu⟩)))
    · intro z hz
      rcases mem_unionM.mp hz with hx|hu
      · exact mem_unionM.mpr (.inl hx)
      obtain ⟨A,ha,hz⟩ := mem_sUnionM.mp hu
      obtain ⟨i,hi⟩ := mem_ranM.mp ha
      exact mem_unionM.mpr (.inr (mem_sUnionM.mpr
        ⟨A,mem_ranM.mpr ⟨i,(mem_restrictM.mp hi).1⟩,hz⟩))
    · have he : (F ⬝ₘ α) = step (input (restrictM F α)) := hstep α hα
      rw [← he]
      exact fun z hz => mem_unionM.mpr (.inr (mem_sUnionM.mpr ⟨_,appM_mem hf hα,hz⟩))

#print axioms close
end E949.CHStage

