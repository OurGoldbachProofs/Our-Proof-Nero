import PrepMorassRep
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

def Stronger (q p : M) : Prop :=
  nodeCode p ⊆ₘ nodeCode q ∧ fstM (topCode p) ⊆ₘ fstM (topCode q) ∧
  vertCode p ⊆ₘ vertCode q ∧ sideCode p ⊆ₘ sideCode q ∧ edgeCode p ⊆ₘ edgeCode q ∧
  ∀ y : M, y ∈ₘ nodeCode q → fstM y ⊆ₘ fstM (topCode p) → y ∈ₘ nodeCode p

theorem stronger_refl (p : M) : Stronger p p :=
  ⟨subM_refl _,subM_refl _,subM_refl _,subM_refl _,subM_refl _,fun _ h _ => h⟩

theorem Stronger.trans {q p r : M} (a : Stronger q p) (b : Stronger p r) : Stronger q r := by
  obtain ⟨an,atop,av,as',ae,ae'⟩ := a
  obtain ⟨bn,bt,bv,bs,be,be'⟩ := b
  exact ⟨fun i h => an i (bn i h),fun i h => atop i (bt i h),fun i h => av i (bv i h),
    fun i h => as' i (bs i h),fun i h => ae i (be i h),
    fun y hy hs => be' y (ae' y hy (fun i h => bt i (hs i h))) hs⟩

theorem right_def {R : M → M → Prop} {f : M → M} (h : Def2 M R) (hf : DefFn1 M f) :
    Def2 M (fun x y => R x (f y)) := by
  exact (Def2.ex_of_def3 ((Def3.of_def2_12 hf).and (Def3.of_def2_02 h))).iff_of_equiv
    fun x y => by simp

theorem both_def {R : M → M → Prop} {f g : M → M} (h : Def2 M R)
    (hf : DefFn1 M f) (hg : DefFn1 M g) : Def2 M (fun x y => R (f x) (g y)) :=
  (right_def (right_def h hg).swap hf).swap

theorem stronger_def : Def2 M Stronger := by
  have n : DefFn1 M nodeCode := defFn1_fstM
  have t : DefFn1 M (fun x => fstM (topCode x)) :=
    by
      unfold topCode
      exact DefFn1.comp (DefFn1.comp defFn1_sndM defFn1_fstM) defFn1_fstM
  have d := DefFn1.comp (M := M) defFn1_sndM defFn1_sndM
  have v : DefFn1 M vertCode := by unfold vertCode; exact DefFn1.comp d defFn1_fstM
  have e := DefFn1.comp d defFn1_sndM
  have a : DefFn1 M sideCode := by unfold sideCode; exact DefFn1.comp e defFn1_fstM
  have c : DefFn1 M edgeCode := by unfold edgeCode; exact DefFn1.comp e defFn1_sndM
  have mn := (right_def Def2.mem n).swap
  exact (both_def def2_subM n n).swap.and ((both_def def2_subM t t).swap.and
    ((both_def def2_subM v v).swap.and ((both_def def2_subM a a).swap.and
      ((both_def def2_subM c c).swap.and (Def2.all_of_def3
        ((Def3.of_def2_02 mn).imp ((Def3.of_def2_12 (both_def def2_subM defFn1_fstM t).swap).imp
          (Def3.of_def2_12 mn))))))))

def Below (q p : M) : Prop := p = emptyM M ∨ (q ≠ emptyM M ∧ Stronger q p)
theorem below_def : Def2 M Below :=
  (Def2.of_def1_right (Def1.eq_const (emptyM M))).or
    ((Def2.of_def1_left (Def1.eq_const (emptyM M)).not).and stronger_def)

theorem below_refl (p : M) : Below p p := by
  by_cases h : p = emptyM M
  · exact Or.inl h
  · exact Or.inr ⟨h,stronger_refl _⟩

theorem Below.trans {p q r : M} (a : Below p q) (b : Below q r) : Below p r := by
  rcases b with he|⟨hne,hb⟩
  · exact Or.inl he
  obtain ⟨h,hp⟩ := a.resolve_left hne
  exact Or.inr ⟨h,hp.trans hb⟩

theorem relation_def : Def1 M (fun z => Below (fstM z) (sndM z)) :=
  Definable.iff_of_equiv (fun x => by simp)
    (Definable.reindex (g := (![0,0] : Fin 2 → Fin 1))
      (both_def below_def defFn1_fstM defFn1_sndM))

noncomputable def relation (P : M) := sepM (P ×ₘ P) relation_def

theorem relation_iff {P p q : M} :
    opairM q p ∈ₘ relation P ↔ (q ∈ₘ P ∧ p ∈ₘ P) ∧ Below q p := by
  simp only [relation,mem_sepM,opairM_mem_prodM,fstM_opairM,sndM_opairM]

noncomputable def forcing (P one : M) (ho : one ∈ₘ P)
    (weak : ∀ x : M, x ∈ₘ P → Below x one) : ForcingPoset M where
  P := P
  le := relation P
  one := one
  one_mem := ho
  le_sub := sepM_sub relation_def
  refl p hp := relation_iff.mpr ⟨⟨hp,hp⟩,below_refl p⟩
  trans p q r a b := relation_iff.mpr ⟨⟨(relation_iff.mp a).1.1,(relation_iff.mp b).1.2⟩,
    (relation_iff.mp a).2.trans (relation_iff.mp b).2⟩
  le_one p hp := relation_iff.mpr ⟨⟨hp,ho⟩,weak p hp⟩

noncomputable def appendTop (P : M) : ForcingPoset M :=
  forcing (insertM (emptyM M) P) (emptyM M) (mem_insertM.mpr (Or.inl rfl))
    (fun _ _ => Or.inl rfl)

#print axioms appendTop
end E949.Prep.Code
