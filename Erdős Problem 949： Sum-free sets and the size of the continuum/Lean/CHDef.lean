import Internal949
import Erdos949Regular

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal Erdos949Regular
open scoped FirstOrder
namespace E949.CHDef
variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]

/-- Pull a predicate back by a binary definable function. -/
theorem pull2 {f : N → N → N} (hf : DefFn2 N f) {P : N → Prop} (hP : Def1 N P) :
    Def2 N (fun x y => P (f x y)) := by
  have h := Def2.ex_of_def3 (Def3.and hf (Def3.of_def1_2 hP))
  exact h.iff_of_equiv fun x y => by simp

theorem modifyRight {P : N → N → Prop} (hP : Def2 N P) {f : N → N} (hf : DefFn1 N f) :
    Def2 N (fun x y => P x (f y)) := by
  have h := Def2.ex_of_def3 ((Def3.of_def2_12 hf).and (Def3.of_def2_02 hP))
  exact h.iff_of_equiv fun x y => by simp

theorem diagonal {P : N → N → Prop} (hP : Def2 N P) : Def1 N (fun x => P x x) :=
  Definable.iff_of_equiv (fun xs => by simp)
    (Definable.reindex (g := (![0,0] : Fin 2 → Fin 1)) hP)

variable (F : CompleteOrderedFieldM N)

noncomputable def add (x y : N) := F.add ⬝ₘ opairM x y
noncomputable def scale (q : ℚ) (x : N) := F.mul ⬝ₘ opairM (q : ElemM F).val x

theorem defAdd : DefFn2 N (add F) := ElemM.defFn2_addF F
theorem defScale (q : ℚ) : DefFn1 N (scale F q) :=
  DefFn2.fix_left (ElemM.defFn2_mulF F) (q : ElemM F).val

theorem scale_val (q : ℚ) (x : ElemM F) :
    scale F q x.val = (q • x).val := by
  rw [Rat.smul_def]
  rfl

theorem add_val (x y : ElemM F) : add F x.val y.val = (x+y).val := rfl

theorem onField1 {P : N → Prop} {Q : ElemM F → Prop}
    (hp : Def1 N P) (hq : ∀ a : ElemM F, P a.val ↔ Q a) :
    Def1 N (fun x => ∃ a : ElemM F, a.val = x ∧ Q a) := by
  apply ((Def1.mem_const F.R).and hp).iff_of_equiv
  intro x
  constructor
  · rintro ⟨hx,h⟩
    exact ⟨⟨x,hx⟩,rfl,(hq _).mp h⟩
  · rintro ⟨a,rfl,h⟩
    exact ⟨a.mem,(hq a).mpr h⟩

theorem onField2 {P : N → N → Prop} {Q : ElemM F → ElemM F → Prop}
    (hp : Def2 N P) (hq : ∀ l a : ElemM F, P l.val a.val ↔ Q l a) :
    Def2 N (fun z x => ∃ l a : ElemM F, l.val = z ∧ a.val = x ∧ Q l a) := by
  apply ((Def2.of_def1_left (Def1.mem_const F.R)).and
    ((Def2.of_def1_right (Def1.mem_const F.R)).and hp)).iff_of_equiv
  intro z x
  constructor
  · rintro ⟨hz,hx,h⟩
    exact ⟨⟨z,hz⟩,⟨x,hx⟩,rfl,rfl,(hq _ _).mp h⟩
  · rintro ⟨l,a,rfl,rfl,h⟩
    exact ⟨l.mem,a.mem,(hq l a).mpr h⟩

variable (S : N)

theorem candidateRaw : Def1 N (fun x => ¬ x ∈ₘ S ∧ ¬ add F x x ∈ₘ S) :=
  (Def1.mem_const S).not.and (diagonal (pull2 (defAdd F) (Def1.mem_const S))).not

theorem candidates : Def1 N (fun x => ∃ a : ElemM F, a.val = x ∧
    a ∉ carrier F S ∧ a+a ∉ carrier F S) :=
  onField1 F (candidateRaw F S) (fun _ => Iff.rfl)

theorem ez : Def2 N (fun z x => ∃ l a : ElemM F,
    l.val = z ∧ a.val = x ∧ a ∈ Ez (carrier F S) l) := by
  have h := pull2 (defAdd F) (Def1.mem_const S)
  apply onField2 F ((Def2.of_def1_right (Def1.mem_const S)).and
    (h.swap.and (modifyRight h (defScale F (1/2))).swap.not))
  intro l a
  rw [scale_val]
  rfl

theorem brl (r : ℚ) : Def2 N (fun z x => ∃ l a : ElemM F,
    l.val = z ∧ a.val = x ∧ a ∈ Brl (carrier F S) r l) := by
  have h := pull2 (defAdd F) (Def1.mem_const S)
  have k := pull2 (defAdd F) (Def1.comp_fn (defScale F r) (Def1.mem_const S))
  apply onField2 F ((Def2.of_def1_right (Def1.mem_const S).not).and
    ((Def2.of_def1_right (diagonal h).not).and
    (h.swap.and (modifyRight k (defScale F (-1))).swap)))
  intro l a
  rw [scale_val, neg_one_smul, add_val, add_val, add_val, ← sub_eq_add_neg, scale_val]
  rfl

theorem test (q : ℚ) : Def1 N (fun x => ∃ a : ElemM F, a.val = x ∧
    a ∈ (fun f : ElemM F => q • f) ''
      {f | f ∈ carrier F S ∧ q • f ∉ carrier F S ∧ (2*q) • f ∉ carrier F S}) := by
  have base := (Def1.mem_const F.R).and ((Def1.mem_const S).and
    ((Def1.comp_fn (defScale F q) (Def1.mem_const S)).not.and
      (Def1.comp_fn (defScale F (2*q)) (Def1.mem_const S)).not))
  have h := Def1.ex_of_def2 ((Def2.of_def1_right base).and (Def2.swap (defScale F q)))
  apply h.iff_of_equiv
  intro x
  constructor
  · rintro ⟨y,⟨hy,hs,hq,hd⟩,he⟩
    let f : ElemM F := ⟨y,hy⟩
    have e : scale F q y = (q • f).val := scale_val F q f
    have e' : scale F (2*q) y = ((2*q) • f).val := scale_val F (2*q) f
    rw [e] at hq he
    rw [e'] at hd
    exact ⟨_,he,f,⟨hs,hq,hd⟩,rfl⟩
  · rintro ⟨a,rfl,f,⟨hs,hq,hd⟩,rfl⟩
    refine ⟨f.val,⟨f.mem,hs,?_,?_⟩,scale_val F q f⟩
    · rw [scale_val]; exact hq
    · rw [scale_val]; exact hd

#print axioms ez
#print axioms brl
#print axioms test
end E949.CHDef
