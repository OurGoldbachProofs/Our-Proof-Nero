import Internal949
import Erdos1127.Model.Bridge

/-! Countable closure under a definable binary relation with countable fibres.
The recursion and its union take place inside the given model, including when
its natural numbers are externally nonstandard. -/

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder

namespace E949.CHClosure

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC] {P : M → M → M → Prop}

theorem countable_image {A : M} {f : M → M} (hf : DefFn1 M f)
    (ha : CardLeM A (omegaM M)) : CardLeM (imageM A hf) (omegaM M) := by
  have hy : ∀ a : M, a ∈ₘ A → f a ∈ₘ imageM A hf :=
    fun a h => (mem_imageM hf).mpr ⟨a,h,rfl⟩
  apply cardLeM_trans _ ha
  apply cardLeM_of_surj (isFuncM_mkFuncM hf hy)
  intro y h
  obtain ⟨a,ha,rfl⟩ := (mem_imageM hf).mp h
  exact ⟨a,ha,appM_mkFuncM hf hy ha⟩

theorem section_def {Q : M → M → Prop} (hQ : Def2 M Q) (R : M) :
    DefFn1 M (fun x => sepM R (Def1.of_def2_left x hQ)) := by
  apply Def2.iff_of_equiv (R := fun x B => ∀ y, y ∈ₘ B ↔ y ∈ₘ R ∧ Q x y)
  · intro x B
    constructor
    · intro h
      exact extM fun y => (mem_sepM _).trans (h y).symm
    · rintro rfl y
      exact mem_sepM _
  · exact Def2.all_of_def3 ((Def3.of_def2_12 Def2.mem.swap).iff
      ((Def3.of_def1_2 (Def1.mem_const R)).and (Def3.of_def2_02 hQ)))

private theorem pairs (hP : Def3 M P) :
    Def2 M (fun p z => ∃ x y, opairM x y = p ∧ P x y z) := by
  have h4 : Definable M (fun xs : Fin 4 → M =>
      opairM (xs 2) (xs 3) = xs 0 ∧ P (xs 2) (xs 3) (xs 1)) :=
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![2,3,0] : Fin 3 → Fin 4)) defFn2_opairM)).and
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![2,3,1] : Fin 3 → Fin 4)) hP))
  apply Def2.ex_of_def3
  exact (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl

private theorem values (hP : Def3 M P) :
    Def2 M (fun H z => ∃ x y, x ∈ₘ H ∧ y ∈ₘ H ∧ P x y z) := by
  have h4 : Definable M (fun xs : Fin 4 → M =>
      xs 2 ∈ₘ xs 0 ∧ xs 3 ∈ₘ xs 0 ∧ P (xs 2) (xs 3) (xs 1)) :=
    (Definable.mem 2 0).and ((Definable.mem 3 0).and
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![2,3,1] : Fin 3 → Fin 4)) hP)))
  apply Def2.ex_of_def3
  exact (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl

theorem close {R X : M} (hP : Def3 M P) (hXR : X ⊆ₘ R) (hX : CardLeM X (omegaM M))
    (small : ∀ x : M, x ∈ₘ R → ∀ y : M, y ∈ₘ R →
      ∃ B : M, CardLeM B (omegaM M) ∧ ∀ z : M, z ∈ₘ R → P x y z → z ∈ₘ B) :
    ∃ W : M, X ⊆ₘ W ∧ W ⊆ₘ R ∧ CardLeM W (omegaM M) ∧
      ∀ x : M, x ∈ₘ W → ∀ y : M, y ∈ₘ W → ∀ z : M, z ∈ₘ R → P x y z → z ∈ₘ W := by
  have inf : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal, subM_refl _⟩
  let step : M → M := fun H => H ∪ₘ sepM R (Def1.of_def2_left H (values hP))
  have hs : DefFn1 M step :=
    DefFn1.comp2 (f := fun H => H) Def2.eq (section_def (values hP) R) defFn2_unionM
  have bound : ∀ H : M, H ⊆ₘ R → CardLeM H (omegaM M) → CardLeM (step H) (omegaM M) := by
    intro H sub count
    have hf := section_def (pairs hP) R
    have hi := countable_image hf (cardLeM_prod inf count count)
    have hu : CardLeM (sUnionM (imageM (H ×ₘ H) hf)) (omegaM M) := by
      refine cardLeM_sUnion inf hi ?_
      intro B hb
      obtain ⟨p,hp,rfl⟩ := (mem_imageM hf).mp hb
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_prodM.mp hp
      obtain ⟨A,ha,contains⟩ := small x (sub x hx) y (sub y hy)
      refine cardLeM_trans (cardLeM_of_subM ?_) ha
      intro z hz
      obtain ⟨hr,a,b,e,hab⟩ := (mem_sepM _).mp hz
      obtain ⟨rfl,rfl⟩ := opairM_inj e
      exact contains z hr hab
    refine cardLeM_union inf count (cardLeM_trans (cardLeM_of_subM ?_) hu)
    intro z hz
    obtain ⟨hr,x,y,hx,hy,hxy⟩ := (mem_sepM _).mp hz
    refine mem_sUnionM.mpr ⟨_,(mem_imageM hf).mpr
      ⟨opairM x y,opairM_mem_prodM.mpr ⟨hx,hy⟩,rfl⟩,?_⟩
    exact (mem_sepM _).mpr ⟨hr,x,y,rfl,hxy⟩
  obtain ⟨F,hF,hzero,hnext⟩ := omega_rec X hs
  have stages : ∀ n : M, n ∈ₘ omegaM M →
      (F ⬝ₘ n) ⊆ₘ R ∧ CardLeM (F ⬝ₘ n) (omegaM M) := by
    have pred : Def1 M (fun n => (F ⬝ₘ n) ⊆ₘ R ∧ CardLeM (F ⬝ₘ n) (omegaM M)) :=
      Def1.comp_fn (DefFn2.fix_left defFn2_appM F)
        ((Def1.of_def2_right R def2_subM).and (Def1.of_def2_right (omegaM M) def2_cardLeM))
    apply omegaM_ind pred
    · rw [hzero]; exact ⟨hXR,hX⟩
    · intro n hn ih
      rw [hnext n hn]
      refine ⟨?_,bound _ ih.1 ih.2⟩
      intro z hz
      rcases mem_unionM.mp hz with h | h
      · exact ih.1 z h
      · exact ((mem_sepM _).mp h).1
  have range : ∀ B : M, B ∈ₘ ranM F → ∃ n : M, n ∈ₘ omegaM M ∧ (F ⬝ₘ n) = B := by
    intro B hb
    obtain ⟨n,hn⟩ := mem_ranM.mp hb
    exact ⟨n,(opairM_mem_prodM.mp (hF.1 _ hn)).1,appM_eq_of_mem hF hn⟩
  have inc : ∀ n : M, n ∈ₘ omegaM M → (F ⬝ₘ n) ⊆ₘ (F ⬝ₘ succOrdM n) := by
    intro n hn
    rw [hnext n hn]
    exact fun _ h => mem_unionM.mpr (Or.inl h)
  have member : ∀ n : M, n ∈ₘ omegaM M → (F ⬝ₘ n) ⊆ₘ sUnionM (ranM F) :=
    fun n hn _ h => mem_sUnionM.mpr ⟨_,appM_mem hF hn,h⟩
  refine ⟨sUnionM (ranM F),hzero ▸ member _ mem_omegaM_zero,?_,?_,?_⟩
  · intro z hz
    obtain ⟨B,hb,hz⟩ := mem_sUnionM.mp hz
    obtain ⟨n,hn,rfl⟩ := range B hb
    exact (stages n hn).1 z hz
  · refine cardLeM_sUnion inf (cardLeM_of_surj hF range) ?_
    intro B hb
    obtain ⟨n,hn,rfl⟩ := range B hb
    exact (stages n hn).2
  · intro x hx y hy z hz hp
    obtain ⟨n,hn,ht⟩ := finite_subset_of_omegaM_chain hF inc (natToM_mem_omegaM 2)
      (isFuncM_mkPairTupleM hx hy)
    have hxn : x ∈ₘ (F ⬝ₘ n) :=
      (opairM_mem_prodM.mp (ht.1 (opairM (emptyM M) x) (mem_pairM.mpr (Or.inl rfl)))).2
    have hyn : y ∈ₘ (F ⬝ₘ n) :=
      (opairM_mem_prodM.mp (ht.1 (opairM (natToM M 1) y) (mem_pairM.mpr (Or.inr rfl)))).2
    apply member _ (mem_omegaM_succ hn)
    rw [hnext n hn]
    exact mem_unionM.mpr (Or.inr ((mem_sepM _).mpr ⟨hz,x,y,hxn,hyn,hp⟩))

#print axioms close
end E949.CHClosure
