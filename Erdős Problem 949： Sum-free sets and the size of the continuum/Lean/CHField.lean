import CHDef

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal Erdos949Regular
open scoped FirstOrder
namespace E949.CHDef
variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]

/-- Composition in the right argument of a definable binary operation. -/
theorem preRight {g : N → N → N} (hg : DefFn2 N g) {f : N → N} (hf : DefFn1 N f) :
    DefFn2 N (fun x y => g x (f y)) := by
  have h : Definable N (k := 4) (fun xs =>
      f (xs 1) = xs 3 ∧ g (xs 0) (xs 3) = xs 2) :=
    (Definable.reindex (g := (![1,3] : Fin 2 → Fin 4)) hf).and
      (Definable.reindex (g := (![0,3,2] : Fin 3 → Fin 4)) hg)
  exact (Definable.ex h).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨u,hu,he⟩
      change f (xs 1) = u at hu
      change g (xs 0) u = xs 2 at he
      rw [← hu] at he
      exact he
    · intro he
      exact ⟨f (xs 1),rfl,he⟩

variable (F : CompleteOrderedFieldM N)

theorem onGraph {g : N → N → N} {f : ElemM F → ElemM F → ElemM F}
    (hg : DefFn2 N g) (he : ∀ a b : ElemM F, g a.val b.val = (f a b).val) :
    Def3 N (fun x y z => ∃ a b : ElemM F, a.val = x ∧ b.val = y ∧ (f a b).val = z) := by
  apply ((Def3.of_def1_0 (Def1.mem_const F.R)).and
    ((Def3.of_def1_1 (Def1.mem_const F.R)).and hg)).iff_of_equiv
  intro x y z
  constructor
  · rintro ⟨hx,hy,h⟩
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,rfl,rfl,(he _ _).symm.trans h⟩
  · rintro ⟨a,b,rfl,rfl,rfl⟩
    exact ⟨a.mem,b.mem,he _ _⟩

theorem addGraph : Def3 N (fun x y z =>
    ∃ a b : ElemM F, a.val = x ∧ b.val = y ∧ (a+b).val = z) :=
  onGraph F (f := (· + ·)) (defAdd F) (add_val F)

theorem mulGraph : Def3 N (fun x y z =>
    ∃ a b : ElemM F, a.val = x ∧ b.val = y ∧ (a*b).val = z) :=
  onGraph F (f := (· * ·)) (ElemM.defFn2_mulF F) (fun _ _ => rfl)

theorem subGraph : Def3 N (fun x y z =>
    ∃ a b : ElemM F, a.val = x ∧ b.val = y ∧ (a-b).val = z) := by
  apply onGraph F (f := (· - ·)) (preRight (defAdd F) (defScale F (-1)))
  intro a b
  rw [scale_val,neg_one_smul,add_val,sub_eq_add_neg]

theorem invGraph : Def2 N (fun x z => ∃ a : ElemM F,
    a.val = x ∧ (a⁻¹).val = z) := by
  have h : Def2 N (fun x y => (x = F.zero ∧ y = F.zero) ∨
      (F.mul ⬝ₘ opairM x y) = F.one) :=
    ((Def2.of_def1_left (Def1.eq_const F.zero)).and
      (Def2.of_def1_right (Def1.eq_const F.zero))).or
        (pull2 (ElemM.defFn2_mulF F) (Def1.eq_const F.one))
  have eq : ∀ a b : ElemM F, ((a.val = F.zero ∧ b.val = F.zero) ∨
      (F.mul ⬝ₘ opairM a.val b.val) = F.one) ↔ a⁻¹ = b := by
    intro a b
    constructor
    · rintro (⟨ha,hb⟩|hm)
      · rw [show a = 0 from ElemM.ext ha, show b = 0 from ElemM.ext hb, inv_zero]
      · have hh : a*b = 1 := ElemM.ext hm
        exact inv_eq_of_mul_eq_one_right hh
    · rintro rfl
      by_cases ha : a = 0
      · rw [ha,inv_zero]
        exact Or.inl ⟨rfl,rfl⟩
      · exact Or.inr (congrArg ElemM.val (mul_inv_cancel₀ ha))
  apply (onField2 F (Q := fun a b => a⁻¹ = b) h eq).iff_of_equiv
  intro x z
  constructor
  · rintro ⟨a,b,rfl,rfl,rfl⟩
    exact ⟨a,rfl,rfl⟩
  · rintro ⟨a,rfl,rfl⟩
    exact ⟨a,a⁻¹,rfl,rfl,rfl⟩

theorem midpoint (S : N) : Def2 N (fun z x => ∃ l a : ElemM F,
    l.val = z ∧ a.val = x ∧ a ∈ (fun b : ElemM F => b + (1/2 : ℚ) • l) ''
      (Ez (carrier F S) l)) := by
  have hs : Def3 N (fun z x b => add F b (scale F (1/2) z) = x) :=
    Definable.reindex (g := (![2,0,1] : Fin 3 → Fin 3))
      (preRight (defAdd F) (defScale F (1/2)))
  apply (Def2.ex_of_def3 ((Def3.of_def2_02 (ez F S)).and hs)).iff_of_equiv
  intro z x
  constructor
  · rintro ⟨u,⟨l,b,rfl,rfl,hb⟩,he⟩
    rw [scale_val,add_val] at he
    exact ⟨l,_,rfl,he,b,hb,rfl⟩
  · rintro ⟨l,a,rfl,rfl,b,hb,rfl⟩
    refine ⟨b.val,⟨l,b,rfl,rfl,hb⟩,?_⟩
    rw [scale_val,add_val]

#print axioms midpoint
#print axioms invGraph
#print axioms subGraph
end E949.CHDef
