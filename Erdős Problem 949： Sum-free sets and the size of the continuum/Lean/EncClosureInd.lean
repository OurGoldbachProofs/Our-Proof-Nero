import EncClosure
import EncReach

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder

namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

/-- A stage is a finite set of points already proved. Each point carried
to the next stage either already belongs or uses premises from this stage. -/
private def advance (rule : M → M → Prop) (A B : M) :=
  ∀ x : M, x ∈ₘ B → x ∈ₘ A ∨ ∃ F : M, F ⊆ₘ A ∧ rule F x

private theorem advance_def {rule : M → M → Prop} (hr : Def2 M rule) :
    Def2 M (advance rule) := by
  have h : Def2 M (fun A x => ∃ F : M, F ⊆ₘ A ∧ rule F x) :=
    Def2.ex_of_def3 ((Def3.of_def2_02 def2_subM.swap).and (Def3.of_def2_12 hr.swap))
  exact Def2.all_of_def3 ((Def3.of_def2_12 Def2.mem.swap).imp
    ((Def3.of_def2_02 Def2.mem.swap).or (Def3.of_def2_02 h)))

private def path (U : M) (rule : M → M → Prop) (A : M) :=
  Relation.ReflTransGen
    (fun a b : M => a ∈ₘ finSubM U ∧ b ∈ₘ finSubM U ∧ advance rule a b)
    (emptyM M) A

private theorem empty_valid (U : M) : emptyM M ∈ₘ finSubM U :=
  mem_finSubM.mpr ⟨fun x hx => (notMem_emptyM x hx).elim, isFiniteM_empty⟩

private theorem path_valid {U A : M} {rule : M → M → Prop} (h : path U rule A) :
    A ∈ₘ finSubM U := by
  induction h with
  | refl => exact empty_valid U
  | tail _ step _ => exact step.2.1

private theorem path_union {U A B : M} {rule : M → M → Prop}
    (h : path U rule A) (k : path U rule B) : path U rule (A ∪ₘ B) := by
  have va := mem_finSubM.mp (path_valid h)
  induction k with
  | refl =>
    have eq : A ∪ₘ emptyM M = A := extM fun x => mem_unionM.trans
      ⟨fun h => h.resolve_right (notMem_emptyM x), Or.inl⟩
    rwa [eq]
  | @tail B C _ step ih =>
    have vc := mem_finSubM.mp step.2.1
    have vu : A ∪ₘ C ∈ₘ finSubM U := by
      refine mem_finSubM.mpr ⟨?_,isFiniteM_union va.2 vc.2⟩
      exact fun x hx => (mem_unionM.mp hx).elim (va.1 x) (vc.1 x)
    refine Relation.ReflTransGen.tail ih ⟨path_valid ih,vu,?_⟩
    intro x hx
    rcases mem_unionM.mp hx with ha|hc
    · exact Or.inl (mem_unionM.mpr (Or.inl ha))
    rcases step.2.2 x hc with hb|⟨F,hf,rulex⟩
    · exact Or.inl (mem_unionM.mpr (Or.inr hb))
    · exact Or.inr ⟨F,fun y hy => mem_unionM.mpr (Or.inr (hf y hy)),rulex⟩

private theorem collect {U : M} {rule : M → M → Prop}
    {S : Set M} (fin : S.Finite)
    (all : ∀ x ∈ S, ∃ A : M, path U rule A ∧ x ∈ₘ A) :
    ∃ A : M, path U rule A ∧ ∀ x ∈ S, x ∈ₘ A := by
  induction S,fin using Set.Finite.induction_on with
  | empty =>
    exact ⟨emptyM M,Relation.ReflTransGen.refl,by simp⟩
  | @insert x s _ _ ih =>
    obtain ⟨A,hA,hx⟩ := all x (Set.mem_insert _ _)
    obtain ⟨B,hB,rest⟩ := ih (fun y hy => all y (Set.mem_insert_of_mem _ hy))
    refine ⟨_,path_union hA hB,?_⟩
    rintro y (rfl|hy)
    · exact mem_unionM.mpr (Or.inl hx)
    · exact mem_unionM.mpr (Or.inr (rest _ hy))

private theorem path_closed (wf : WellFounded (L_ZFC.Mem (M := M))) {U : M}
    {rule : M → M → Prop} (hr : Def2 M rule) {x : M} (hx : Least U rule x) :
    ∃ A : M, path U rule A ∧ x ∈ₘ A := by
  have d : Def1 M (fun y => ∃ A : M, A ∈ₘ finSubM U ∧
      Reach (finSubM U) (advance rule) (emptyM M) A ∧ y ∈ₘ A) :=
    Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const _)).and
      ((Def2.of_def1_right (Def1.of_def2_left _ (reach_def _ (advance_def hr)))).and Def2.mem))
  let W := sepM U d
  have get : ∀ y : M, y ∈ₘ W → ∃ A : M, path U rule A ∧ y ∈ₘ A := by
    intro y hy
    obtain ⟨A,ha,hr',hyA⟩ := ((mem_sepM d).mp hy).2
    exact ⟨A,(reach_iff wf (empty_valid U) ha).mp hr',hyA⟩
  apply get x
  apply hx.2 W (sepM_sub d)
  intro F hf y hy ruley
  have f := mem_finSubM.mp hf
  obtain ⟨A,hA,sub⟩ := collect ((finite_absolute wf F).mp f.2) (fun z hz => get z (f.1 z hz))
  have hsing : insertM y (emptyM M) ∈ₘ finSubM U := by
    refine mem_finSubM.mpr ⟨?_,isFiniteM_insert isFiniteM_empty⟩
    intro z hz
    rw [(mem_insertM.mp hz).resolve_right (notMem_emptyM z)]
    exact hy
  have k : path U rule (insertM y (emptyM M)) := by
    refine Relation.ReflTransGen.tail hA ⟨path_valid hA,hsing,?_⟩
    intro z hz
    rw [(mem_insertM.mp hz).resolve_right (notMem_emptyM z)]
    exact Or.inr ⟨F,sub,ruley⟩
  exact (mem_sepM d).mpr ⟨hy,_,hsing,(reach_iff wf (empty_valid U) hsing).mpr k,
    mem_insertM.mpr (Or.inl rfl)⟩

/-- External induction for the model's least closed subset. The predicate
P need not be definable in the model. -/
theorem least_ind (wf : WellFounded (L_ZFC.Mem (M := M))) {U : M}
    {rule : M → M → Prop} (hr : Def2 M rule) {P : M → Prop}
    (step : ∀ F : M, IsFiniteM F → F ⊆ₘ U → (∀ y : M, y ∈ₘ F → P y) →
      ∀ x : M, x ∈ₘ U → rule F x → P x)
    {x : M} (hx : Least U rule x) : P x := by
  have induction_stage : ∀ A : M, path U rule A → ∀ y : M, y ∈ₘ A → P y := by
    intro A h
    induction h with
    | refl => exact fun y hy => (notMem_emptyM y hy).elim
    | tail _ advanceStep ih =>
      intro y hy
      rcases advanceStep.2.2 y hy with h|⟨F,hF,hrule⟩
      · exact ih y h
      have prev := mem_finSubM.mp advanceStep.1
      exact step F (isFiniteM_of_subM hF prev.2) (subM_trans hF prev.1)
        (fun z hz => ih z (hF z hz)) y ((mem_finSubM.mp advanceStep.2.1).1 y hy) hrule
  obtain ⟨A,hA,hxA⟩ := path_closed wf hr hx
  exact induction_stage A hA x hxA

#print axioms least_ind
end E949.Enc
