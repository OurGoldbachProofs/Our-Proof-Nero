import PrepGraph
import PrepTowerSplit
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing E949.CHStage
open scoped FirstOrder
namespace E949.Prep
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem shape_bound {A K C : M} (hk : IsInfCardinalM K)
    (large : CardLeM (succCardM (omegaM M)) K)
    (exp : ∀ H, CardLeM H K → CardLeM (funsM (omegaM M) H) K)
    (palette : CardLeM C K) (ne : ∃ p, p ∈ₘ A)
    {shape e top : M → M} (hs : DefFn1 M shape) (he : DefFn1 M e) (ht : DefFn1 M top)
    (mem : ∀ p, p ∈ₘ A → shape p ∈ₘ C)
    (count : ∀ p, p ∈ₘ A → CardLeM (top p) (omegaM M))
    (enum : ∀ p, p ∈ₘ A → IsFuncM (e p) (top p) (omegaM M))
    (matchEq : ∀ p q, p ∈ₘ A → q ∈ₘ A → shape p = shape q →
      (∀ x, x ∈ₘ top p → x ∈ₘ top q → (e p ⬝ₘ x) = (e q ⬝ₘ x)) → p=q) :
    CardLeM A K := by
  have hw : IsInfCardinalM (omegaM M) := ⟨omegaM_isCardinal,subM_refl _⟩
  let spread := fun p => top p ×ₘ omegaM M
  have ds : DefFn1 M spread := product_def ht (DefFn1.const _)
  let R := sUnionM (imageM A ds)
  let codes := fun H => smallSub (omegaM M) H ×ₘ C
  have dc : DefFn1 M codes := product_def (smallSub_def _) (DefFn1.const _)
  have sub : Def2 M (fun r q => fstM r ⊆ₘ e q) := by
    have h := Def2.ex_of_def3 ((Def3.of_def2_12 he).and (Def3.of_def2_02 def2_subM))
    have h' : Def2 M (fun y q => y ⊆ₘ e q) := h.iff_of_equiv fun y q => by simp
    exact (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_fstM).and
      (Def3.of_def2_12 h'.swap))).iff_of_equiv fun r q => by simp
  have eq : Def2 M (fun r q => sndM r = shape q) := by
    exact (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_sndM).and
      (Def3.of_def2_12 hs))).iff_of_equiv fun r q => by simp [eq_comm]
  apply thin_cover (μ := omegaM M) (R := R) (X := emptyM M) hw hk large
    (fun _ h => (notMem_emptyM _ h).elim)
    (cardLeM_of_subM (fun _ h => (notMem_emptyM _ h).elim)) ne ds
    (fun p hp x hx => mem_sUnionM.mpr ⟨_,(mem_imageM ds).mpr ⟨p,hp,rfl⟩,hx⟩)
    (fun p hp => cardLeM_trans (cardLeM_prod hw (count p hp) (cardLeM_refl _))
      (cardLeM_of_subM hk.2)) dc
    (fun H h => cardLeM_prod hk (smallSub_bound hk (exp H h)) palette) _ (sub.and eq)
  · intro W _ _ p hp
    let D := (e p) ∩ₘ W
    have dw : D ⊆ₘ W := fun _ h => (mem_interM.mp h).2
    have dp : D ⊆ₘ e p := fun _ h => (mem_interM.mp h).1
    have dm := cardLeM_trans (cardLeM_of_subM (subM_trans dp (enum p hp).1))
      (cardLeM_prod hw (count p hp) (cardLeM_refl _))
    refine ⟨D,dw,dm,fun H dh _ => ⟨opairM D (shape p),
      opairM_mem_prodM.mpr ⟨mem_smallSub.mpr ⟨dh,dm⟩,mem p hp⟩,?_,?_⟩⟩
    · rw [fstM_opairM,sndM_opairM]; exact ⟨dp,rfl⟩
    · intro q hq test qw
      rw [fstM_opairM,sndM_opairM] at test
      apply matchEq p q hp hq test.2
      intro x xp xq
      exact (appM_eq_of_mem (enum q hq) (test.1 _ (mem_interM.mpr
        ⟨opairM_appM_mem (enum p hp) xp,qw _ (opairM_mem_prodM.mpr
        ⟨xq,appM_mem (enum p hp) xp⟩)⟩))).symm
  · intro H L hl r hr
    obtain ⟨d,hd,c,hc,rfl⟩ := mem_prodM.mp hr
    have h := mem_smallSub.mp hd
    exact opairM_mem_prodM.mpr ⟨mem_smallSub.mpr ⟨subM_trans h.1 hl,h.2⟩,hc⟩
#print axioms shape_bound
end E949.Prep
