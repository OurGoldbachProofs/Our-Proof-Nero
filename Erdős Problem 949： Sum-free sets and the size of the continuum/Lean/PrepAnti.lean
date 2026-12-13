import CHSelect
import Erdos1127.Forcing.Cardinals

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder

namespace E949.Prep
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

/-- Select representatives of a maximal incompatible family in each
definable fibre. The map to the forcing need not be injective on A. -/
theorem pick_anti (P : ForcingPoset M) {κ A C : M} (hκ : IsInfCardinalM κ)
    (cc : IsKappaCCM P (succCardM κ))
    {val : M → M} (hv : DefFn1 M val)
    (inside : ∀ x, x ∈ₘ A → val x ∈ₘ P.P)
    {test : M → M → Prop} (ht : Def2 M test) :
    ∃ pick : M → M, DefFn1 M pick ∧ ∀ r, r ∈ₘ C →
      CardLeM (pick r) κ ∧ (∀ x, x ∈ₘ pick r → x ∈ₘ A ∧ test r x) ∧
      ∀ x, x ∈ₘ A → test r x → ∃ y, y ∈ₘ pick r ∧ compat P (val x) (val y) := by
  have left : Def2 M (fun x b => compat P (val x) b) :=
    (Def2.ex_of_def3 ((Def3.of_def2_02 hv).and
      (Def3.of_def2_12 (def2_compat P).swap))).iff_of_equiv fun x b => by simp
  have both : Def2 M (fun x y => compat P (val x) (val y)) :=
    (Def2.ex_of_def3 ((Def3.of_def2_12 hv).and
      (Def3.of_def2_02 left))).iff_of_equiv fun x y => by simp
  let D := fun x y => ¬ x = y ∧ compat P (val x) (val y)
  have hd : Def2 M D := Def2.eq.not.and both
  obtain ⟨pick,defPick,_,spec⟩ := CH.greedy_select (A ∪ₘ C)
    ((Def2.of_def1_right (Def1.mem_const A)).and ht) hd
    (fun _ _ _ h => mem_unionM.mpr (.inl h.1))
    (fun _ _ _ _ _ _ h => ⟨Ne.symm h.1,compat_symm P h.2⟩)
    (fun _ _ _ _ h => h.1 rfl)
  refine ⟨pick,defPick,?_⟩
  intro r hr
  obtain ⟨_,members,indep,maximal⟩ := spec r (mem_unionM.mpr (.inr hr))
  have refl : ∀ x, x ∈ₘ A → compat P (val x) (val x) :=
    fun x hx => ⟨_,inside x hx,P.refl _ (inside x hx),P.refl _ (inside x hx)⟩
  refine ⟨?_,members,?_⟩
  · have anti : IsAntichainM P (imageM (pick r) hv) := by
      constructor
      · intro p hp
        obtain ⟨x,hx,rfl⟩ := (mem_imageM hv).mp hp
        exact inside x (members x hx).1
      · intro p q hp hq ne comp
        obtain ⟨x,hx,rfl⟩ := (mem_imageM hv).mp hp
        obtain ⟨y,hy,rfl⟩ := (mem_imageM hv).mp hq
        exact indep x hx y hy ⟨fun h => ne (congrArg val h),comp⟩
    have maps : ∀ x, x ∈ₘ pick r → val x ∈ₘ imageM (pick r) hv :=
      fun x hx => (mem_imageM hv).mpr ⟨x,hx,rfl⟩
    have inj : CardLeM (pick r) (imageM (pick r) hv) := by
      refine ⟨_,isFuncM_mkFuncM hv maps,?_⟩
      intro x hx y hy e
      rw [appM_mkFuncM hv maps hx,appM_mkFuncM hv maps hy] at e
      by_contra ne
      exact indep x hx y hy ⟨ne,by rw [e]; exact refl y (members y hy).1⟩
    have lt := cardM_lt_iff.mpr (cc.2 _ anti)
    rw [cardM_eq_self cc.1.1] at lt
    exact cardLeM_trans inj (cardLeM_trans
      (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _)))
      (cardLeM_of_subM ((succCardM_spec hκ.1).2.2.2 _ lt (cardM_isCardinal _))))
  · intro x hx tx
    by_cases h : x ∈ₘ pick r
    · exact ⟨x,h,refl x hx⟩
    obtain ⟨y,hy,hxy⟩ := maximal x ⟨hx,tx⟩ h
    exact ⟨y,hy,hxy.2⟩

#print axioms pick_anti
end E949.Prep
