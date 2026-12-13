import CHStage
import CHClosureFamily
import CHSuccessor

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder

namespace E949.CHStage
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

private theorem finite_pair (x y : M) : IsFiniteM (pairM x y) := by
  have eq : pairM x y = insertM x (insertM y (emptyM M)) := extM fun z => by simp
  rw [eq]
  exact isFiniteM_insert (isFiniteM_insert isFiniteM_empty)

private theorem countable_pair (x y : M) : CardLeM (pairM x y) (omegaM M) := by
  have eq : pairM x y = (pairM x x ∪ₘ pairM y y) := extM fun z => by simp
  rw [eq]
  exact cardLeM_union ⟨omegaM_isCardinal,subM_refl _⟩
    (CH.countable_singleton _) (CH.countable_singleton _)

/-- A single internal recursion chooses a point of U and a responder at
each countable stage. Each later responder has the prescribed colour
with every earlier chosen point of U. -/
theorem block_sequence (W β U d : M) {colour : M → M → M → Prop}
    (hd : Def3 M colour) (sub : U ⊆ₘ W) (large : ¬ CardLeM U (omegaM M))
    (same : ∀ x : M, x ∈ₘ U → colour x β d)
    (extend : ∀ B : M, B ⊆ₘ W → CardLeM B (omegaM M) →
      ∃ y : M, y ∈ₘ W ∧ ¬ y ∈ₘ B ∧ ∀ x : M, x ∈ₘ B → colour x β d → colour x y d) :
    ∃ f : M, IsFuncM f (succCardM (omegaM M)) (powersetM W) ∧
      (∀ i : M, i ∈ₘ succCardM (omegaM M) →
        (∃ x : M, x ∈ₘ (f ⬝ₘ i)) ∧ IsFiniteM (f ⬝ₘ i)) ∧
      ∀ i : M, i ∈ₘ succCardM (omegaM M) →
      ∀ j : M, j ∈ₘ succCardM (omegaM M) → i ∈ₘ j →
        (∀ x : M, x ∈ₘ (f ⬝ₘ i) → ¬ x ∈ₘ (f ⬝ₘ j)) ∧
        ∃ x : M, x ∈ₘ (f ⬝ₘ i) ∧ ∃ y : M, y ∈ₘ (f ⬝ₘ j) ∧ colour x y d := by
  let D := sepM (powersetM W) (Def1.of_def2_right (omegaM M) def2_cardLeM)
  have mem : ∀ B : M, B ∈ₘ D ↔ B ⊆ₘ W ∧ CardLeM B (omegaM M) := by
    intro B
    exact (mem_sepM _).trans (and_congr mem_powersetM Iff.rfl)
  have first : ∀ B : M, B ∈ₘ D → ∃ x : M, x ∈ₘ U ∧ ¬ x ∈ₘ B := by
    intro B hb
    by_contra! hn
    exact large (cardLeM_trans (cardLeM_of_subM hn) ((mem B).mp hb).2)
  obtain ⟨pick,hpick,spec₁⟩ := CH.select_internal D U Def2.mem.swap.not first
  have col : Def2 M (fun x y => colour x y d) := Def2.of_def3_third d hd
  have reply : Def2 M (fun B y => ¬ y ∈ₘ B ∧
      ∀ x : M, x ∈ₘ B → colour x β d → colour x y d) :=
    Def2.mem.swap.not.and (Def2.all_of_def3
      ((Def3.of_def2_02 Def2.mem.swap).imp
        ((Def3.of_def1_2 (Def1.of_def2_right β col)).imp (Def3.of_def2_12 col.swap))))
  obtain ⟨respond,hrespond,spec₂⟩ := CH.select_internal D W reply
    (fun B hb => extend B ((mem B).mp hb).1 ((mem B).mp hb).2)
  let used := fun f : M => sUnionM (ranM f)
  have hu : DefFn1 M used := defFn1_ranM.comp defFn1_sUnionM
  have step : DefFn1 M (fun f => pairM (pick (used f)) (respond (used f))) :=
    DefFn1.comp2 (hu.comp hpick) (hu.comp hrespond) defFn2_pairM
  have ho := (succCardM_spec (M := M) omegaM_isCardinal).1.1
  obtain ⟨f,_,hf,hstep⟩ := transfinite_rec step (succCardM (omegaM M)) ho
  let prior := fun i => used (restrictM f i)
  have cut : ∀ i : M, i ∈ₘ succCardM (omegaM M) →
      (∀ j : M, j ∈ₘ i → (f ⬝ₘ j) ⊆ₘ W ∧ CardLeM (f ⬝ₘ j) (omegaM M)) → prior i ∈ₘ D := by
    intro i hi ih
    have hr := isFuncM_restrict hf (ho.1 i hi)
    have each : ∀ A : M, A ∈ₘ ranM (restrictM f i) → A ⊆ₘ W ∧ CardLeM A (omegaM M) := by
      intro A ha
      obtain ⟨j,hj,rfl⟩ := (range_iff hr).mp ha
      rw [appM_restrict hf (ho.1 i hi) hj]
      exact ih j hj
    apply (mem _).mpr
    constructor
    · intro x hx
      obtain ⟨A,hA,ha⟩ := mem_sUnionM.mp hx
      exact (each A hA).1 x ha
    · exact cardLeM_sUnion ⟨omegaM_isCardinal,subM_refl _⟩
        (range_bound hr (smaller_than_succ omegaM_isCardinal hi)) (fun A ha => (each A ha).2)
  have all : ∀ i : M, i ∈ₘ succCardM (omegaM M) →
      (f ⬝ₘ i) ⊆ₘ W ∧ CardLeM (f ⬝ₘ i) (omegaM M) := by
    have pred : Def1 M (fun i => i ∈ₘ succCardM (omegaM M) →
        (f ⬝ₘ i) ⊆ₘ W ∧ CardLeM (f ⬝ₘ i) (omegaM M)) :=
      (Def1.mem_const _).imp (Def1.comp_fn (DefFn2.fix_left defFn2_appM f)
        ((Def1.of_def2_right W def2_subM).and (Def1.of_def2_right _ def2_cardLeM)))
    intro i hi
    refine ord_ind pred (fun j _ ih hj => ?_) i (isOrdinalM_mem ho hi) hi
    have h := cut j hj (fun k hk => ih k hk (ho.1 j hj k hk))
    rw [hstep j hj]
    refine ⟨?_,countable_pair _ _⟩
    intro x hx
    rcases mem_pairM.mp hx with rfl|rfl
    · exact sub _ (spec₁ _ h).1
    · exact (spec₂ _ h).1
  have valid : ∀ i : M, i ∈ₘ succCardM (omegaM M) → prior i ∈ₘ D :=
    fun i hi => cut i hi (fun j hj => all j (ho.1 i hi j hj))
  refine ⟨f,codomain_reduce hf ?_,?_,?_⟩
  · intro A hA
    obtain ⟨i,hi,rfl⟩ := (range_iff hf).mp hA
    exact mem_powersetM.mpr (all i hi).1
  · intro i hi
    rw [hstep i hi]
    exact ⟨⟨_,mem_pairM.mpr (.inl rfl)⟩,finite_pair _ _⟩
  · intro i hi j hj hij
    have earlier : (f ⬝ₘ i) ⊆ₘ prior j := fun x hx =>
      mem_sUnionM.mpr ⟨_,mem_ranM.mpr ⟨i,mem_restrictM.mpr
        ⟨opairM_appM_mem hf hi,i,hij,_,rfl⟩⟩,hx⟩
    have left : pick (prior i) ∈ₘ (f ⬝ₘ i) := by
      rw [hstep i hi]
      exact mem_pairM.mpr (.inl rfl)
    have right : respond (prior j) ∈ₘ (f ⬝ₘ j) := by
      rw [hstep j hj]
      exact mem_pairM.mpr (.inr rfl)
    refine ⟨?_,_,left,_,right,(spec₂ _ (valid j hj)).2.2 _ (earlier _ left)
      (same _ (spec₁ _ (valid i hi)).1)⟩
    intro x hx hx'
    rw [hstep j hj] at hx'
    rcases mem_pairM.mp hx' with rfl|rfl
    · exact (spec₁ _ (valid j hj)).2 (earlier _ hx)
    · exact (spec₂ _ (valid j hj)).2.1 (earlier _ hx)

#print axioms block_sequence
end E949.CHStage
