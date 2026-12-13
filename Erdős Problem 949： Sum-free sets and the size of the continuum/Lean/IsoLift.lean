import IsoCode
import Generic949
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Iso.Presentation
variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]
    {X : Type*} [AddCommGroup X]
    (A : Presentation N X) (ℙ : ForcingPoset N) {G : Set N} (hG : IsGenericFilter ℙ G)

theorem closed : ∀ x, x ∈ₘ A.U → ∀ y, y ∈ₘ A.U → A.add x y ∈ₘ A.U := by
  intro x hx y hy
  obtain ⟨a,rfl⟩ := (A.rep x).mp hx
  obtain ⟨b,rfl⟩ := (A.rep y).mp hy
  rw [A.law]
  exact A.mem _

/-- Transport addition by embedding its internal graph. No absoluteness of
the formula that originally defined addition is assumed. -/
noncomputable def lift : Presentation (ForcingExt ℙ hG) X := by
  have hd : DefFn1 N (fun p => A.add (fstM p) (sndM p)) :=
    DefFn1.comp2 defFn1_fstM defFn1_sndM A.definable
  let graph := mkFuncM (A.U ×ₘ A.U) hd
  have into : ∀ p : N, p ∈ₘ (A.U ×ₘ A.U) → A.add (fstM p) (sndM p) ∈ₘ A.U := by
    intro p hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prodM.mp hp
    rw [fstM_opairM,sndM_opairM]
    exact A.closed _ hx _ hy
  have hg : IsFuncM graph (A.U ×ₘ A.U) A.U := isFuncM_mkFuncM hd into
  refine ⟨embedG ℙ hG A.U,fun x => embedG ℙ hG (A.e x),
    fun _ _ h => A.inj ((embedG_inj ℙ hG).mp h),?_,
    fun x y => embedG ℙ hG graph ⬝ₘ opairM x y,?_,?_⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := (mem_embedG_iff ℙ hG z A.U).mp hz
      obtain ⟨a,rfl⟩ := (A.rep x).mp hx
      exact ⟨a,rfl⟩
    · rintro ⟨x,rfl⟩
      exact (embedG_mem_iff ℙ hG).mpr (A.mem _)
  · have d : DefFn1 (ForcingExt ℙ hG) (fun p => embedG ℙ hG graph ⬝ₘ p) :=
      DefFn2.fix_left defFn2_appM _
    have comp : Definable (ForcingExt ℙ hG) (fun a : Fin 4 → ForcingExt ℙ hG =>
        opairM (a 0) (a 1) = a 3 ∧ (embedG ℙ hG graph ⬝ₘ a 3) = a 2) :=
      (Definable.reindex (g := (![0,1,3] : Fin 3 → Fin 4)) defFn2_opairM).and
        (Definable.reindex (g := (![3,2] : Fin 2 → Fin 4)) d)
    exact (Definable.ex comp).iff_of_equiv fun a => by
      constructor
      · rintro ⟨p,hp,he⟩
        change opairM (a 0) (a 1) = p at hp
        change (embedG ℙ hG graph ⬝ₘ p) = a 2 at he
        rw [← hp] at he
        exact he
      · intro he
        exact ⟨opairM (a 0) (a 1),rfl,he⟩
  · intro x y
    have hp := opairM_mem_prodM.mpr ⟨A.mem x,A.mem y⟩
    have he : (graph ⬝ₘ opairM (A.e x) (A.e y)) = A.e (x+y) := by
      unfold graph
      rw [appM_mkFuncM hd into hp,fstM_opairM,sndM_opairM,A.law]
    rw [← embedG_opairM,embedG_appM ℙ hG hg hp,he]

#print axioms lift
end E949.Iso.Presentation
