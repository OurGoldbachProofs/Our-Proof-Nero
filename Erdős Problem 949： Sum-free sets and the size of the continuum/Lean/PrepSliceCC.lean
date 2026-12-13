import PrepGraph
import PrepFoot
import PrepLayer
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing E949.CHStage
open scoped FirstOrder
namespace E949.Layer
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem slice_cc (D : M) {θ I μ κ : M} (hθ : regularOn θ I)
    (hm : IsInfCardinalM μ) (hk : IsInfCardinalM κ)
    (big : CardLeM (succCardM μ) κ) (mk : CardLeM μ κ)
    (exp : ∀ H, CardLeM H κ → CardLeM (funsM μ H) κ)
    (cnt : CardLeM I μ) (sub : ∀ i, i ∈ₘ I → (θ ⬝ₘ i) ⊆ₘ μ) :
    IsKappaCCM (slicePoset D hθ) (succCardM κ) := by
  have sk := succCardM_spec hk.1
  have inf : IsInfCardinalM (succCardM κ) := ⟨sk.1,subM_trans hk.2 (sk.1.1.1 _ sk.2.2.1)⟩
  refine ⟨inf,?_⟩
  intro A anti
  have sm := fun i hi => cardLeM_of_subM (sub i hi)
  have c := fun p hp => (mem_slicePoset_iff D hθ).mp (anti.1 p hp)
  have bound : CardLeM A κ := by
    by_cases ne : ∃ p, p ∈ₘ A
    · apply Prep.graph_bound hm hk big mk exp ne (graph_def I) (foot_def I)
        (fun p hp => graph_bound (c p hp) hm cnt sm)
        (fun p hp => foot_bound (c p hp) hm cnt sm)
      · intro p q hp hq agree
        by_contra h
        apply anti.2 p q hp hq h
        apply slice_compat D hθ (anti.1 p hp) (anti.1 q hq)
        intro i hi a ha hb
        have x := (graph_mem (c p hp)).mpr ⟨hi,opairM_appM_mem ((c p hp).2 i hi).1 ha⟩
        have y : opairM i a ∈ₘ foot I q :=
          mem_domM.mpr ⟨_,(graph_mem (c q hq)).mpr ⟨hi,opairM_appM_mem ((c q hq).2 i hi).1 hb⟩⟩
        exact (appM_eq_of_mem ((c q hq).2 i hi).1
          ((graph_mem (c q hq)).mp (agree _ _ x y).2).2).symm
      · intro p hp x y hxy
        exact (opairM_mem_prodM.mp (graph_sub (c p hp) sub _ hxy)).2
    · exact cardLeM_of_subM (fun x hx => (ne ⟨x,hx⟩).elim)
  exact ⟨cardLeM_trans bound (cardLeM_of_subM (sk.1.1.1 _ sk.2.2.1)),
    fun e => not_cardLeM_of_ord_lt sk.1 sk.2.2.1
      (cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm e)) bound)⟩
#print axioms slice_cc
end E949.Layer

