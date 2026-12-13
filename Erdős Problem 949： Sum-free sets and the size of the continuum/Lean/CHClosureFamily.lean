import CHClosure

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder

namespace E949.CH
variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]

/-- A requirement on an internal set follows from closure under a definable
binary operation with internally countable sets of possible outputs. -/
def Feasible (R : N) (Q : N → Prop) : Prop :=
  ∃ P, Def3 N P ∧
    (∀ x, x ∈ₘ R → ∀ y, y ∈ₘ R → ∃ B : N, CardLeM B (omegaM N) ∧
      ∀ z, z ∈ₘ R → P x y z → z ∈ₘ B) ∧
    ∀ W : N, W ⊆ₘ R → (∃ x, x ∈ₘ W) →
      (∀ x, x ∈ₘ W → ∀ y, y ∈ₘ W → ∀ z, z ∈ₘ R → P x y z → z ∈ₘ W) → Q W

theorem countable_singleton (x : N) : CardLeM (pairM x x) (omegaM N) := by
  have hi : pairM x x = imageM (omegaM N) (DefFn1.const x) := by
    apply extM
    intro z
    rw [mem_pairM,mem_imageM]
    constructor
    · rintro (rfl | rfl) <;> exact ⟨emptyM N,mem_omegaM_zero,rfl⟩
    · rintro ⟨_,_,rfl⟩
      exact Or.inl rfl
  rw [hi]
  exact CHClosure.countable_image _ (cardLeM_refl _)

variable {R : N} {Q T : N → Prop}

theorem Feasible.and (h : Feasible R Q) (k : Feasible R T) :
    Feasible R (fun W => Q W ∧ T W) := by
  obtain ⟨P,hP,sP,cP⟩ := h
  obtain ⟨D,hD,sD,cD⟩ := k
  refine ⟨_,hP.or hD,?_,?_⟩
  · intro x hx y hy
    obtain ⟨A,ha,pa⟩ := sP x hx y hy
    obtain ⟨B,hb,pb⟩ := sD x hx y hy
    refine ⟨A ∪ₘ B,cardLeM_union ⟨omegaM_isCardinal,subM_refl _⟩ ha hb,?_⟩
    intro z hz hd
    exact mem_unionM.mpr (hd.imp (pa z hz) (pb z hz))
  · intro W sub ne close
    exact ⟨cP W sub ne (fun x hx y hy z hz hp => close x hx y hy z hz (.inl hp)),
      cD W sub ne (fun x hx y hy z hz hd => close x hx y hy z hz (.inr hd))⟩

theorem Feasible.mono (h : Feasible R Q) (imp : ∀ W, Q W → T W) :
    Feasible R T := by
  obtain ⟨P,hP,sP,cP⟩ := h
  exact ⟨P,hP,sP,fun W sub ne c => imp W (cP W sub ne c)⟩

theorem Feasible.const (R x : N) (hx : x ∈ₘ R) : Feasible R (fun W => x ∈ₘ W) := by
  refine ⟨_,Def3.of_def1_2 (Def1.eq_const x),?_,?_⟩
  · intro a _ b _
    exact ⟨pairM x x,countable_singleton x,fun z _ hz => mem_pairM.mpr (.inl hz)⟩
  · rintro W _ ⟨a,ha⟩ close
    exact close a ha a ha x hx rfl

theorem Feasible.obtain (h : Feasible R Q) (x : N) (hx : x ∈ₘ R) :
    ∃ W, W ⊆ₘ R ∧ CardLeM W (omegaM N) ∧ Q W := by
  obtain ⟨P,hP,sP,cP⟩ := h
  have sub : pairM x x ⊆ₘ R := by
    intro y hy
    rcases mem_pairM.mp hy with rfl | rfl <;> exact hx
  obtain ⟨W,hw,subw,count,closed⟩ := CHClosure.close hP sub (countable_singleton x) sP
  exact ⟨W,subw,count,cP W subw ⟨x,hw x (mem_pairM.mpr (.inl rfl))⟩ closed⟩

theorem Feasible.orForall {α : Type*} {p q : α → Prop} {T : α → N → Prop}
    (hp : Feasible R (fun W => ∀ a, p a → T a W))
    (hq : Feasible R (fun W => ∀ a, q a → T a W)) :
    Feasible R (fun W => ∀ a, p a ∨ q a → T a W) :=
  (hp.and hq).mono fun _ h a hor => hor.elim (h.1 a) (h.2 a)

theorem Feasible.eqForall {α : Type*} {a : α} {T : α → N → Prop}
    (h : Feasible R (T a)) : Feasible R (fun W => ∀ b, b = a → T b W) :=
  h.mono fun W hW b he => he.symm ▸ hW

#print axioms Feasible.obtain
#print axioms Feasible.and
end E949.CH
