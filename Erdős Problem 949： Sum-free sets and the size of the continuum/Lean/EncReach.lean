import Finite949
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

def ClosedOn (edge : M → M → Prop) (K C : M) : Prop :=
  ∀ x : M, ∀ y : M, x ∈ₘ C → y ∈ₘ K → edge x y → y ∈ₘ C

def ReachesWithin (edge : M → M → Prop) (a b K : M) : Prop :=
  ∀ C : M, C ⊆ₘ K → a ∈ₘ C → ClosedOn edge K C → b ∈ₘ C

def Reach (U : M) (edge : M → M → Prop) (a b : M) : Prop :=
  ∃ K : M, IsFiniteM K ∧ K ⊆ₘ U ∧ a ∈ₘ K ∧ ReachesWithin edge a b K

theorem closed_def {edge : M → M → Prop} (he : Def2 M edge) :
    Def2 M (ClosedOn edge) := by
  have h4 : Definable M (fun v : Fin 4 → M => v 2 ∈ₘ v 1 → v 3 ∈ₘ v 0 →
      edge (v 2) (v 3) → v 3 ∈ₘ v 1) :=
    (Definable.mem 2 1).imp ((Definable.mem 3 0).imp
      ((Definable.iff_of_equiv (fun a => by simp)
        (Definable.reindex (g := (![2,3] : Fin 2 → Fin 4)) he)).imp (Definable.mem 3 1)))
  have h3 : Def3 M (fun K C x => ∀ y : M, x ∈ₘ C → y ∈ₘ K → edge x y → y ∈ₘ C) :=
    (Definable.all h4).iff_of_equiv fun a => by simp only [Fin.snoc]; rfl
  exact Def2.all_of_def3 h3

theorem within_def {edge : M → M → Prop} (he : Def2 M edge) :
    Def3 M (ReachesWithin edge) := by
  have h4 : Definable M (fun v : Fin 4 → M => v 3 ⊆ₘ v 2 → v 0 ∈ₘ v 3 →
      ClosedOn edge (v 2) (v 3) → v 1 ∈ₘ v 3) :=
    (Definable.iff_of_equiv (fun a => by simp)
      (Definable.reindex (g := (![3,2] : Fin 2 → Fin 4)) def2_subM)).imp
    ((Definable.mem 0 3).imp ((Definable.iff_of_equiv (fun a => by simp)
        (Definable.reindex (g := (![2,3] : Fin 2 → Fin 4)) (closed_def he))).imp
      (Definable.mem 1 3)))
  exact (Definable.all h4).iff_of_equiv fun a => by simp only [ReachesWithin,Fin.snoc]; rfl

theorem reach_def (U : M) {edge : M → M → Prop} (he : Def2 M edge) :
    Def2 M (Reach U edge) :=
  Def2.ex_of_def3 ((Def3.of_def1_2 def1_isFiniteM).and
    ((Def3.of_def1_2 (Def1.of_def2_right U def2_subM)).and
      ((Def3.of_def2_02 Def2.mem).and (within_def he))))

theorem reach_iff (wf : WellFounded (L_ZFC.Mem (M := M))) {U : M}
    {edge : M → M → Prop} {a b : M} (ha : a ∈ₘ U) (_hb : b ∈ₘ U) :
    Reach U edge a b ↔ Relation.ReflTransGen (fun x y => x ∈ₘ U ∧ y ∈ₘ U ∧ edge x y) a b := by
  let P := Relation.ReflTransGen (fun x y => x ∈ₘ U ∧ y ∈ₘ U ∧ edge x y) a
  constructor
  · rintro ⟨K,hf,sub,hk,all⟩
    obtain ⟨C,_,hc⟩ := finite_realize (((finite_absolute wf K).mp hf).sep P)
    have mem : ∀ x, x ∈ₘ C ↔ x ∈ₘ K ∧ P x := fun x => Set.ext_iff.mp hc x
    apply ((mem b).mp (all C (fun x hx => ((mem x).mp hx).1)
      ((mem a).mpr ⟨hk,.refl⟩) ?_)).2
    intro x y hx hy e
    obtain ⟨hx,hp⟩ := (mem x).mp hx
    exact (mem y).mpr ⟨hy,hp.tail ⟨sub x hx,sub y hy,e⟩⟩
  · intro path
    clear _hb
    induction path with
    | refl =>
      obtain ⟨K,hf,hk⟩ := finite_realize (Set.finite_singleton a)
      have mem : ∀ x, x ∈ₘ K ↔ x = a := fun x => Set.ext_iff.mp hk x
      exact ⟨K,hf,fun x hx => ((mem x).mp hx).symm ▸ ha,(mem _).mpr rfl,fun _ _ h _ => h⟩
    | @tail b c _ step ih =>
      obtain ⟨K,hf,sub,hk,all⟩ := ih
      have incl : K ⊆ₘ insertM c K := fun _ h => mem_insertM.mpr (Or.inr h)
      refine ⟨insertM c K,isFiniteM_insert hf,?_,incl _ hk,?_⟩
      · intro x hx
        rcases mem_insertM.mp hx with rfl|h
        · exact step.2.1
        · exact sub _ h
      intro C _ hca closed
      have hbc := all (C ∩ₘ K) (fun _ h => (mem_interM.mp h).2)
        (mem_interM.mpr ⟨hca,hk⟩) (fun x y hx hy e =>
          mem_interM.mpr ⟨closed x y (mem_interM.mp hx).1 (incl _ hy) e,hy⟩)
      exact closed b c (mem_interM.mp hbc).1 (mem_insertM.mpr (Or.inl rfl)) step.2.2

def Condition (U : M) (edge : M → M → Prop) (good : M → Prop) (a : M) : Prop :=
  ∀ b : M, b ∈ₘ U → Reach U edge a b → good b

theorem condition_def (U : M) {edge : M → M → Prop} {good : M → Prop}
    (he : Def2 M edge) (hg : Def1 M good) : Def1 M (Condition U edge good) :=
  Def1.all_of_def2 ((Def2.of_def1_right (Def1.mem_const U)).imp
    ((reach_def U he).imp (Def2.of_def1_right hg)))

theorem condition_iff (wf : WellFounded (L_ZFC.Mem (M := M))) {U : M}
    {edge : M → M → Prop} {good : M → Prop} {a : M} (ha : a ∈ₘ U) :
    Condition U edge good a ↔ ∀ b : M,
      Relation.ReflTransGen (fun x y => x ∈ₘ U ∧ y ∈ₘ U ∧ edge x y) a b → good b := by
  constructor
  · intro h b path
    have hb : b ∈ₘ U := by
      cases path with
      | refl => exact ha
      | tail _ step => exact step.2.1
    exact h _ hb ((reach_iff wf ha hb).mpr path)
  · exact fun h b hb hr => h _ ((reach_iff wf ha hb).mp hr)

#print axioms condition_iff
#print axioms condition_def
end E949.Enc
