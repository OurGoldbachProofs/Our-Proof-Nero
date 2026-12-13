import PrepJoint
import PrepSliceCC
import PrepAnti
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing E949.CHStage
open scoped FirstOrder
namespace E949.Layer
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem joint_cc (D : M) {θ I μ κ : M} (hθ : regularOn θ I)
    (hm : IsInfCardinalM μ) (hk : IsInfCardinalM κ)
    (big : CardLeM (succCardM μ) κ) (mk : CardLeM μ κ)
    (exp : ∀ H, CardLeM H κ → CardLeM (funsM μ H) κ)
    (cnt : CardLeM I μ) (sub : ∀ i, i ∈ₘ I → (θ ⬝ₘ i) ⊆ₘ μ)
    (P : ForcingPoset M) (cc : IsKappaCCM P (succCardM κ)) :
    IsKappaCCM (prodPoset P (slicePoset D hθ)) (succCardM κ) := by
  have sk := succCardM_spec hk.1
  refine ⟨cc.1,?_⟩
  intro A anti
  have sm := fun i hi => cardLeM_of_subM (sub i hi)
  have parts : ∀ p, p ∈ₘ A → fstM p ∈ₘ P.P ∧ sndM p ∈ₘ (slicePoset D hθ).P ∧
      opairM (fstM p) (sndM p) = p := by
    intro p hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prodM.mp (anti.1 p hp)
    rw [fstM_opairM,sndM_opairM]
    exact ⟨hx,hy,rfl⟩
  have c := fun p hp => (mem_slicePoset_iff D hθ).mp (parts p hp).2.1
  have bound : CardLeM A κ := by
    apply Prep.joint P (val := fstM) hm hk big mk exp
      (defFn1_sndM.comp (graph_def I)) (defFn1_sndM.comp (foot_def I))
      (fun p hp => graph_bound (c p hp) hm cnt sm)
      (fun p hp => foot_bound (c p hp) hm cnt sm)
    · intro p q hp hq comp agree
      by_contra h
      apply anti.2 p q hp hq h
      have lc : Forcing.compat (slicePoset D hθ) (sndM p) (sndM q) := by
        apply slice_compat D hθ (parts p hp).2.1 (parts q hq).2.1
        intro i hi a ha hb
        have x := (graph_mem (c p hp)).mpr ⟨hi,opairM_appM_mem ((c p hp).2 i hi).1 ha⟩
        have y : opairM i a ∈ₘ foot I (sndM q) :=
          mem_domM.mpr ⟨_,(graph_mem (c q hq)).mpr ⟨hi,opairM_appM_mem ((c q hq).2 i hi).1 hb⟩⟩
        exact (appM_eq_of_mem ((c q hq).2 i hi).1
          ((graph_mem (c q hq)).mp (agree _ _ x y)).2).symm
      obtain ⟨a,ha,ap,aq⟩ := comp
      obtain ⟨b,hb,bp,bq⟩ := lc
      refine ⟨opairM a b,opairM_mem_prodM.mpr ⟨ha,hb⟩,?_,?_⟩
      · rw [← (parts p hp).2.2]
        exact ple_prodPoset_iff.mpr ⟨ap,bp⟩
      · rw [← (parts q hq).2.2]
        exact ple_prodPoset_iff.mpr ⟨aq,bq⟩
    · intro p hp x y hxy
      exact (opairM_mem_prodM.mp (graph_sub (c p hp) sub _ hxy)).2
    · intro C test ht
      exact Prep.pick_anti P hk cc defFn1_fstM (fun p hp => (parts p hp).1) ht
  exact ⟨cardLeM_trans bound (cardLeM_of_subM (sk.1.1.1 _ sk.2.2.1)),
    fun e => not_cardLeM_of_ord_lt sk.1 sk.2.2.1
      (cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm e)) bound)⟩
#print axioms joint_cc
end E949.Layer
