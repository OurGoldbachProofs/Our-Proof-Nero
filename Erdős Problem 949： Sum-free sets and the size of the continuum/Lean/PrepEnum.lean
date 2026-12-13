import CHSelect
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Prep
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem inj_def : Def3 M IsInjM := by
  refine Def3.iff_of_equiv ?_ (Def3.of_formula (isInjF 0 1 2))
  intro f X Y
  exact realize_isInjF_iff (n := 3) 0 1 2 Empty.elim ![f,X,Y]

theorem enumerate {A : M} {t : M → M} (dt : DefFn1 M t)
    (small : ∀ p, p ∈ₘ A → CardLeM (t p) (omegaM M)) :
    ∃ e : M → M, DefFn1 M e ∧ ∀ p, p ∈ₘ A → IsInjM (e p) (t p) (omegaM M) := by
  have rel : Def2 M (fun p f => IsInjM f (t p) (omegaM M)) := by
    have h := Def2.ex_of_def3 ((Def3.of_def2_02 dt).and
      (Def3.of_def2_12 (Def2.of_def3_third (omegaM M) inj_def)))
    exact h.iff_of_equiv fun _ _ => by simp
  obtain ⟨e,de,spec⟩ := CH.select_internal A
    (powersetM (sUnionM (imageM A dt) ×ₘ omegaM M)) rel (by
      intro p hp
      obtain ⟨f,hf⟩ := small p hp
      refine ⟨f,mem_powersetM.mpr ?_,hf⟩
      intro z hz
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_prodM.mp (hf.1.1 z hz)
      exact opairM_mem_prodM.mpr ⟨mem_sUnionM.mpr ⟨_,(mem_imageM dt).mpr ⟨p,hp,rfl⟩,ha⟩,hb⟩)
  exact ⟨e,de,fun p hp => (spec p hp).2⟩

theorem index_def {e : M → M} (de : DefFn1 M e) :
    DefFn2 M (fun p x => e p ⬝ₘ x) := by
  have h4 : Definable M (fun a : Fin 4 → M => e (a 0) = a 3 ∧ (a 3 ⬝ₘ a 1) = a 2) :=
    (Definable.iff_of_equiv (fun a => by simp)
      (Definable.reindex (g := (![0,3] : Fin 2 → Fin 4)) de)).and
    (Definable.iff_of_equiv (fun a => by simp)
      (Definable.reindex (g := (![3,1,2] : Fin 3 → Fin 4)) defFn2_appM))
  exact (Definable.ex h4).iff_of_equiv fun a => by simp [Fin.snoc]; rfl

theorem enum_comp {e f : M → M} (de : DefFn1 M e) (df : DefFn1 M f) :
    DefFn1 M (fun p => e p ⬝ₘ f p) := DefFn1.comp2 de df defFn2_appM

#print axioms enumerate
#print axioms index_def
end E949.Prep
