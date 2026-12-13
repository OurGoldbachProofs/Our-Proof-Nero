import Internal949
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder
namespace E949.CHStage
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem powerset_mono {X Y : M} (h : CardLeM X Y) :
    CardLeM (powersetM X) (powersetM Y) := by
  obtain ⟨f,hf⟩ := h
  have hd := DefFn2.fix_left defFn2_funcImgM f
  have image : ∀ A : M, A ∈ₘ powersetM X → funcImgM f A ∈ₘ powersetM Y := by
    intro A ha
    apply mem_powersetM.mpr
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_funcImgM.mp hy
    exact appM_mem hf.1 (mem_powersetM.mp ha _ hx)
  have back : ∀ A : M, A ∈ₘ powersetM X → ∀ x : M, x ∈ₘ X →
      ((f ⬝ₘ x) ∈ₘ funcImgM f A ↔ x ∈ₘ A) := by
    intro A ha x hx
    constructor
    · intro hy
      obtain ⟨z,hz,he⟩ := mem_funcImgM.mp hy
      exact hf.2 z (mem_powersetM.mp ha z hz) x hx he ▸ hz
    · intro h
      exact mem_funcImgM.mpr ⟨x,h,rfl⟩
  refine ⟨_,isFuncM_mkFuncM hd image,?_⟩
  intro A ha B hb eq
  rw [appM_mkFuncM hd image ha,appM_mkFuncM hd image hb] at eq
  apply extM
  intro x
  constructor
  · intro h
    have hx := mem_powersetM.mp ha x h
    rw [← back B hb x hx,← eq,back A ha x hx]
    exact h
  · intro h
    have hx := mem_powersetM.mp hb x h
    rw [← back A ha x hx,eq,back B hb x hx]
    exact h

private theorem eval_def :
    Def2 M (fun f p => sndM p ∈ₘ (f ⬝ₘ fstM p)) := by
  have mem : Def2 M (fun p v => sndM p ∈ₘ v) := by
    apply Def2.iff_of_equiv (R := fun p v => ∃ y, sndM p = y ∧ y ∈ₘ v)
    · intro p v; simp
    · exact Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_sndM).and
        (Def3.of_def2_12 Def2.mem.swap))
  have app : Def3 M (fun f p v => (f ⬝ₘ fstM p) = v) := by
    have h : Definable M (k := 4) (fun xs =>
        fstM (xs 1) = xs 3 ∧ (xs 0 ⬝ₘ xs 3) = xs 2) :=
      (Definable.reindex (g := (![1,3] : Fin 2 → Fin 4)) defFn1_fstM).and
        (Definable.reindex (g := (![0,3,2] : Fin 3 → Fin 4)) defFn2_appM)
    exact (Definable.ex h).iff_of_equiv fun xs => by
      constructor
      · rintro ⟨u,hu,he⟩
        change fstM (xs 1) = u at hu
        change (xs 0 ⬝ₘ u) = xs 2 at he
        rw [← hu] at he
        exact he
      · intro he
        exact ⟨fstM (xs 1),rfl,he⟩
  exact (Def2.ex_of_def3 (app.and (Def3.of_def2_12 mem))).iff_of_equiv fun f p => by simp

/-- A sequence of subsets is a subset of the product, internally in M. -/
theorem funs_powerset_code (X Y : M) :
    CardLeM (funsM X (powersetM Y)) (powersetM (X ×ₘ Y)) := by
  let code := fun f : M => sepM (X ×ₘ Y) (Def1.of_def2_left f eval_def)
  have spec : ∀ f p : M, p ∈ₘ code f ↔
      p ∈ₘ (X ×ₘ Y) ∧ sndM p ∈ₘ (f ⬝ₘ fstM p) :=
    fun f _ => mem_sepM (Def1.of_def2_left f eval_def)
  have hd : DefFn1 M code := by
    apply Def2.iff_of_equiv (R := fun f A =>
       ∀ p, p ∈ₘ A ↔ p ∈ₘ (X ×ₘ Y) ∧ sndM p ∈ₘ (f ⬝ₘ fstM p))
    · intro f A
      constructor
      · intro h
        exact extM fun p => (spec f p).trans (h p).symm
      · rintro rfl
        exact spec f
    · exact Def2.all_of_def3 ((Def3.of_def2_12 Def2.mem.swap).iff
        ((Def3.of_def1_2 (Def1.mem_const _)).and (Def3.of_def2_02 eval_def)))
  have image : ∀ f : M, f ∈ₘ funsM X (powersetM Y) → code f ∈ₘ powersetM (X ×ₘ Y) :=
    fun f _ => mem_powersetM.mpr (fun p h => ((spec f p).mp h).1)
  have read : ∀ f : M, f ∈ₘ funsM X (powersetM Y) → ∀ x : M, x ∈ₘ X →
      ∀ y : M, opairM x y ∈ₘ code f ↔ y ∈ₘ (f ⬝ₘ x) := by
    intro f hf x hx y
    rw [spec, fstM_opairM, sndM_opairM]
    exact ⟨And.right,fun h =>
      ⟨opairM_mem_prodM.mpr ⟨hx,mem_powersetM.mp (appM_mem (mem_funsM.mp hf) hx) y h⟩,h⟩⟩
  refine ⟨_,isFuncM_mkFuncM hd image,?_⟩
  intro f hf g hg eq
  rw [appM_mkFuncM hd image hf,appM_mkFuncM hd image hg] at eq
  apply func_extM (mem_funsM.mp hf) (mem_funsM.mp hg)
  intro x hx
  apply extM
  intro y
  rw [← read f hf x hx y,eq,read g hg x hx y]

theorem countable_real_code :
    CardLeM (funsM (omegaM M) (powersetM (omegaM M))) (powersetM (omegaM M)) :=
  cardLeM_trans (funs_powerset_code _ _) (powerset_mono
    (cardLeM_prod ⟨omegaM_isCardinal,subM_refl _⟩ (cardLeM_refl _) (cardLeM_refl _)))

#print axioms countable_real_code
end E949.CHStage
