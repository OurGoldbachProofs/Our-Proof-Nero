import DoubleSystem
import DoubleSpace
import PrepSelect
import EncDef
import CHSelect
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Double
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

private theorem eq_image {g : M → M} (hg : DefFn1 M g) {X : M}
    (hinj : ∀ x, x ∈ₘ X → ∀ y, y ∈ₘ X → g x = g y → x = y) :
    CardEqM X (imageM X hg) := by
  have hy : ∀ x, x ∈ₘ X → g x ∈ₘ imageM X hg :=
    fun x hx => (mem_imageM hg).mpr ⟨x,hx,rfl⟩
  refine ⟨mkFuncM X hg, ⟨isFuncM_mkFuncM hg hy, ?_⟩,?_⟩
  · intro a ha b hb eq
    rw [appM_mkFuncM hg hy ha,appM_mkFuncM hg hy hb] at eq
    exact hinj a ha b hb eq
  · intro y h
    obtain ⟨x,hx,rfl⟩ := (mem_imageM hg).mp h
    exact ⟨x,hx,appM_mkFuncM hg hy hx⟩

variable {κ E I R : M} {size group root top branch : M → M}
    {mark : M → M → M} {height closed : M → M}
    {coarse : M → M → M → M} {fine : M → M → M} {colour : M → M → M → Prop}
variable (s : System κ E I R size group root top branch mark height closed coarse fine)
include s
theorem System.late (hc : Def3 M colour) (late : Prep.Late κ colour) :
    ∃ J : M, J ⊆ₘ I ∧ CardEqM J (succCardM (omegaM M)) ∧
      ∀ i, i ∈ₘ J → ∀ j, j ∈ₘ J → i ∈ₘ j →
      ∃ A : M, A ⊆ₘ group i ∧ CardEqM A (size i) ∧
        ∀ x, x ∈ₘ A → ∀ y, y ∈ₘ (root j \ₘ R) →
          ∃ c, colour (mark (root i) x) y c ∧ top j ⊆ₘ c := by
  let B := fun j => root j \ₘ R
  have dB : DefFn1 M B := s.defRoot.comp (DefFn2.fix_right defFn2_sdiffM R)
  let good := fun i j => ∃ A : M, A ⊆ₘ group i ∧ CardEqM A (size i) ∧
        ∀ x, x ∈ₘ A → ∀ y, y ∈ₘ B j →
          ∃ c, colour (mark (root i) x) y c ∧ top j ⊆ₘ c
  have dg : Def2 M good := by
    unfold good
    apply Enc.curry₂
    apply Enc.ex_def
    have p : DefFn1 M (@fstM M _ _) := defFn1_fstM
    have q : DefFn1 M (@sndM M _ _) := defFn1_sndM
    refine Def1.and (Enc.comp₂ def2_subM q ((p.comp p).comp s.defGroup)) ?_
    refine Def1.and (Enc.comp₂ def2_cardEqM q ((p.comp p).comp s.defSize)) ?_
    apply Enc.all_def
    refine Def1.imp (Enc.comp₂ Def2.mem q (p.comp q)) ?_
    apply Enc.all_def
    refine Def1.imp (Enc.comp₂ Def2.mem q ((((p.comp p).comp p).comp q).comp dB)) ?_
    apply Enc.ex_def
    have u := (((p.comp p).comp p).comp p)
    exact Def1.and (Enc.comp₃ hc
      (DefFn1.comp2 ((u.comp p).comp s.defRoot) ((p.comp p).comp q) s.defMark)
      (p.comp q) q) (Enc.comp₂ def2_subM ((u.comp q).comp s.defTop) q)
  let bad := fun i => sepM I (Def1.of_def2_left i dg.not)
  have db : DefFn1 M bad := CH.fiber_def I dg.not
  have bsub : ∀ j, j ∈ₘ I → B j ⊆ₘ κ := by
    intro j hj y hy
    obtain ⟨_,hf⟩ := s.card j hj
    obtain ⟨x,hx,_⟩ := hf.2 _ (s.large j hj)
    exact s.branchSub j hj x hx y (s.inBranch j hj x hx y (mem_sdiffM.mp hy).1)
  have blocks : Prep.Blocks I B := by
    refine ⟨fun j hj => isFiniteM_of_subM (fun _ h => (mem_sdiffM.mp h).1)
      (s.finiteRoot j hj), ?_⟩
    intro i j hi hj ne x hx hy
    apply (mem_sdiffM.mp hx).2
    rw [← s.rootDelta i j hi hj ne]
    exact mem_interM.mpr ⟨(mem_sdiffM.mp hx).1,(mem_sdiffM.mp hy).1⟩
  have count : ∀ i, i ∈ₘ I → CardLeM (bad i) (omegaM M) := by
    intro i hi
    let g := mark (root i)
    have hg : DefFn1 M g := DefFn2.fix_left s.defMark (root i)
    have inj : ∀ x, x ∈ₘ group i → ∀ y, y ∈ₘ group i → g x = g y → x = y := by
      intro x hx y hy h
      by_contra ne
      apply (mem_sdiffM.mp (s.marked i hi x hx)).2
      have hy' : g y ∈ₘ branch y := (mem_sdiffM.mp (s.marked i hi y hy)).1
      rw [← h] at hy'
      have hr := mem_interM.mpr ⟨(mem_sdiffM.mp (s.marked i hi x hx)).1,hy'⟩
      rwa [s.delta i hi x y hx hy ne] at hr
    have sub : imageM (group i) hg ⊆ₘ κ := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := (mem_imageM hg).mp hx
      exact s.branchSub i hi z hz _ (mem_sdiffM.mp (s.marked i hi z hz)).1
    obtain ⟨D,hD,ok⟩ := late (size i) (imageM (group i) hg) I B top
      (s.reg i hi) (s.large i hi) sub
      (cardEqM_trans (cardEqM_symm (eq_image hg inj)) (s.card i hi))
      s.many dB s.defTop bsub s.topCountable blocks
    refine cardLeM_trans (cardLeM_of_subM ?_) hD
    intro j hj
    obtain ⟨hjI,hbad⟩ := (mem_sepM _).mp hj
    by_contra hn
    obtain ⟨Y,hY,card,col⟩ := ok j hjI hn
    have dy := Def1.comp_fn hg (Def1.mem_const Y)
    let A := sepM (group i) dy
    have ha : A ⊆ₘ group i := fun _ h => ((mem_sepM dy).mp h).1
    have he : imageM A hg = Y := by
      apply extM
      intro y
      constructor
      · intro hy
        obtain ⟨x,hx,rfl⟩ := (mem_imageM hg).mp hy
        exact ((mem_sepM dy).mp hx).2
      · intro hy
        obtain ⟨x,hx,rfl⟩ := (mem_imageM hg).mp (hY y hy)
        exact (mem_imageM hg).mpr ⟨x,(mem_sepM dy).mpr ⟨hx,hy⟩,rfl⟩
    apply hbad
    refine ⟨A,ha,cardEqM_trans (eq_image hg (fun x hx y hy =>
      inj x (ha x hx) y (ha y hy))) ?_,fun x hx => (col _ ((mem_sepM dy).mp hx).2).2⟩
    rwa [he]
  obtain ⟨J,sub,many,avoid⟩ := step_thin s.indices s.many db count
  refine ⟨J,sub,many,?_⟩
  intro i hi j hj lt
  exact Classical.byContradiction fun hn => avoid i hi j hj lt ((mem_sepM _).mpr ⟨sub j hj,hn⟩)

#print axioms System.late
end E949.Double

