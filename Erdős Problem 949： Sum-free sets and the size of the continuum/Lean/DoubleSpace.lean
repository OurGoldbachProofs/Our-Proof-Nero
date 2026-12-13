import CHRequests
import CHSuccessor

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model E949.CHStage
open scoped FirstOrder

namespace E949.Double
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC] {I : M}

private theorem succ_count {x : M} (h : x ∈ₘ succCardM (omegaM M)) :
    CardLeM (succOrdM x) (omegaM M) := by
  have eq : succOrdM x = (pairM x x ∪ₘ x) := by
    apply extM
    intro z
    rw [mem_succOrdM,mem_unionM,mem_pairM,or_self]
  rw [eq]
  exact cardLeM_union ⟨omegaM_isCardinal,subM_refl _⟩
    (CH.countable_singleton x) (smaller_than_succ omegaM_isCardinal h)

private theorem later {a b : M} (ha : a ∈ₘ succCardM (omegaM M))
    (hb : b ∈ₘ succCardM (omegaM M)) (avoid : ¬ b ∈ₘ succOrdM a) :
    a ∈ₘ b := by
  have ho := (succCardM_spec (M := M) omegaM_isCardinal).1.1
  rcases ord_trichotomy (isOrdinalM_mem ho ha) (isOrdinalM_mem ho hb) with h|e|h
  · exact h
  · exact (avoid (mem_succOrdM.mpr (.inl e.symm))).elim
  · exact (avoid (mem_succOrdM.mpr (.inr h))).elim

/-- Growing recursion avoiding one fixed countable set and the countable
exceptions attached to all previously selected indices. -/
theorem thin (sub : I ⊆ₘ succCardM (omegaM M)) (eq : CardEqM I (succCardM (omegaM M)))
    {C : M} (small : CardLeM C (omegaM M)) {bad : M → M} (hd : DefFn1 M bad)
    (count : ∀ i, i ∈ₘ I → CardLeM (bad i) (omegaM M)) :
    ∃ J : M, J ⊆ₘ I ∧ CardEqM J (succCardM (omegaM M)) ∧
      (∀ i, i ∈ₘ J → ¬ i ∈ₘ C) ∧
      ∀ i, i ∈ₘ J → ∀ j, j ∈ₘ J → i ∈ₘ j → ¬ j ∈ₘ bad i := by
  have hω : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal,subM_refl _⟩
  have hs := succCardM_spec (M := M) omegaM_isCardinal
  have ho := hs.1.1
  let omitSet : M → M := fun i => succOrdM i ∪ₘ bad i
  have defOmit : DefFn1 M omitSet := DefFn1.comp2 defFn1_succOrdM hd defFn2_unionM
  let blocked := fun B => C ∪ₘ sUnionM (imageM B defOmit)
  have defBlocked : DefFn1 M blocked :=
    ((image_def defOmit).comp defFn1_sUnionM).comp (DefFn2.fix_left defFn2_unionM C)
  have fresh : ∀ B, B ∈ₘ smallSub I → ∃ y, y ∈ₘ I ∧ ¬ y ∈ₘ blocked B := by
    intro B hb
    obtain ⟨hbi,cb⟩ := mem_smallSub.mp hb
    have bound : CardLeM (blocked B) (omegaM M) := by
      apply cardLeM_union hω small
      apply cardLeM_sUnion hω (image_bound defOmit cb)
      intro A ha
      obtain ⟨i,hi,rfl⟩ := (mem_imageM defOmit).mp ha
      exact cardLeM_union hω (succ_count (sub i (hbi i hi))) (count i (hbi i hi))
    by_contra no
    have h : I ⊆ₘ blocked B := fun i hi =>
      Classical.byContradiction (fun hn => no ⟨i,hi,hn⟩)
    exact not_cardLeM_of_ord_lt hs.1 hs.2.2.1
      (cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm eq))
        (cardLeM_trans (cardLeM_of_subM h) bound))
  obtain ⟨pick,hpick,valid⟩ := CH.select_internal (smallSub I) I
    (CH.family_mem_def defBlocked).not fresh
  have cut : DefFn1 M (fun g => ranM g ∩ₘ I) :=
    defFn1_ranM.comp (DefFn2.fix_right defFn2_interM I)
  obtain ⟨F,_,hf,step⟩ := transfinite_rec (cut.comp hpick) (succCardM (omegaM M)) ho
  let prior := fun i => ranM (restrictM F i) ∩ₘ I
  have spec : ∀ i, i ∈ₘ succCardM (omegaM M) →
      (F ⬝ₘ i) ∈ₘ I ∧ ¬ (F ⬝ₘ i) ∈ₘ blocked (prior i) := by
    intro i hi
    rw [step i hi]
    apply valid
    refine mem_smallSub.mpr ⟨fun _ h => (mem_interM.mp h).2,?_⟩
    exact cardLeM_trans (cardLeM_of_subM (fun _ h => (mem_interM.mp h).1))
      (range_bound (isFuncM_restrict hf (ho.1 i hi)) (smaller_than_succ omegaM_isCardinal hi))
  have inc : ∀ i, i ∈ₘ succCardM (omegaM M) → ∀ j, j ∈ₘ succCardM (omegaM M) →
      i ∈ₘ j → (F ⬝ₘ i) ∈ₘ (F ⬝ₘ j) ∧ ¬ (F ⬝ₘ j) ∈ₘ bad (F ⬝ₘ i) := by
    intro i hi j hj hij
    have h : (F ⬝ₘ i) ∈ₘ prior j := mem_interM.mpr
      ⟨mem_ranM.mpr ⟨i,mem_restrictM.mpr
        ⟨opairM_appM_mem hf hi,i,hij,_,rfl⟩⟩,(spec i hi).1⟩
    have avoid : ¬ (F ⬝ₘ j) ∈ₘ omitSet (F ⬝ₘ i) := fun e =>
      (spec j hj).2 (mem_unionM.mpr (.inr (mem_sUnionM.mpr
        ⟨_,(mem_imageM defOmit).mpr ⟨_,h,rfl⟩,e⟩)))
    exact ⟨later (sub _ (spec i hi).1) (sub _ (spec j hj).1)
      (fun e => avoid (mem_unionM.mpr (.inl e))),fun e => avoid (mem_unionM.mpr (.inr e))⟩
  have incl : ranM F ⊆ₘ I := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := (range_iff hf).mp hx
    exact (spec i hi).1
  refine ⟨ranM F,incl,cardLeM_antisymm (cardLeM_of_subM (subM_trans incl sub))
    ⟨F,hf,?_⟩,?_,?_⟩
  · intro i hi j hj e
    rcases ord_trichotomy (isOrdinalM_mem ho hi) (isOrdinalM_mem ho hj) with h|he|h
    · have h' := (inc i hi j hj h).1
      rw [e] at h'
      exact (mem_irreflM _ h').elim
    · exact he
    · have h' := (inc j hj i hi h).1
      rw [e] at h'
      exact (mem_irreflM _ h').elim
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := (range_iff hf).mp hx
    exact fun e => (spec i hi).2 (mem_unionM.mpr (.inl e))
  · intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := (range_iff hf).mp hx
    obtain ⟨j,hj,rfl⟩ := (range_iff hf).mp hy
    rcases ord_trichotomy (isOrdinalM_mem ho hi) (isOrdinalM_mem ho hj) with h|he|h
    · exact (inc i hi j hj h).2
    · rw [he] at hxy
      exact (mem_irreflM _ hxy).elim
    · exact (mem_irreflM _ (ord_mem_trans (isOrdinalM_mem ho (sub _ (spec i hi).1))
        hxy (inc j hj i hi h).1)).elim

theorem spaced (sub : I ⊆ₘ succCardM (omegaM M)) (eq : CardEqM I (succCardM (omegaM M)))
    {top : M → M} (hd : DefFn1 M top) (ht : ∀ i, i ∈ₘ I → top i ∈ₘ succCardM (omegaM M))
    {m : M} (hm : m ∈ₘ succCardM (omegaM M)) :
    ∃ J : M, J ⊆ₘ I ∧ CardEqM J (succCardM (omegaM M)) ∧
      (∀ i, i ∈ₘ J → m ∈ₘ i) ∧
      ∀ i, i ∈ₘ J → ∀ j, j ∈ₘ J → i ∈ₘ j → top i ∈ₘ j := by
  obtain ⟨J,hj,hcard,init,next'⟩ := thin sub eq (succ_count hm) (hd.comp defFn1_succOrdM)
    (fun i hi => succ_count (ht i hi))
  exact ⟨J,hj,hcard,fun i hi => later hm (sub i (hj i hi)) (init i hi),
    fun i hi j hh lt => later (ht i (hj i hi)) (sub j (hj j hh)) (next' i hi j hh lt)⟩

theorem step_thin (sub : I ⊆ₘ succCardM (omegaM M)) (eq : CardEqM I (succCardM (omegaM M)))
    {bad : M → M} (hd : DefFn1 M bad)
    (count : ∀ i, i ∈ₘ I → CardLeM (bad i) (omegaM M)) :
    ∃ J : M, J ⊆ₘ I ∧ CardEqM J (succCardM (omegaM M)) ∧
      ∀ i, i ∈ₘ J → ∀ j, j ∈ₘ J → i ∈ₘ j → ¬ j ∈ₘ bad i := by
  obtain ⟨J,hj,hcard,_,avoid⟩ := thin sub eq (CH.countable_singleton (emptyM M)) hd count
  exact ⟨J,hj,hcard,avoid⟩

#print axioms spaced
#print axioms step_thin
end E949.Double
