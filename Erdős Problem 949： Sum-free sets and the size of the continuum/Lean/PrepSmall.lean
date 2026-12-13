import CHRequests
import CHFunMono
import PowerCode

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder

namespace E949.Prep

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

noncomputable def smallSub (μ H : M) : M :=
  sepM (powersetM H) (Def1.of_def2_right μ def2_cardLeM)

theorem mem_smallSub {μ A H : M} : A ∈ₘ smallSub μ H ↔ A ⊆ₘ H ∧ CardLeM A μ := by
  rw [smallSub,mem_sepM,mem_powersetM]

theorem smallSub_def (μ : M) : DefFn1 M (smallSub μ) := by
  apply CHStage.defined_set
  exact ((def2_subM.swap).and (Def2.of_def1_right
    (Def1.of_def2_right μ def2_cardLeM))).iff_of_equiv fun _ _ => mem_smallSub.symm

theorem smallSub_bound {μ κ H : M} (hκ : IsInfCardinalM κ)
    (hexp : CardLeM (funsM μ H) κ) :
    CardLeM (smallSub μ H) κ := by
  have hr := CHStage.image_bound defFn1_ranM hexp
  have he := cardLeM_trans (CH.countable_singleton (emptyM M)) (cardLeM_of_subM hκ.2)
  apply cardLeM_trans _ (cardLeM_union hκ he hr)
  apply cardLeM_of_subM
  intro A ha
  obtain ⟨sub,count⟩ := mem_smallSub.mp ha
  rw [mem_unionM]
  by_cases ne : ∃ a, a ∈ₘ A
  · obtain ⟨g,hg,surj⟩ := exists_surj_of_cardLeM count ne
    have hg' : IsFuncM g μ H := by
      constructor
      · intro p hp
        obtain ⟨a,ha,b,hb,rfl⟩ := mem_prodM.mp (hg.1 p hp)
        exact opairM_mem_prodM.mpr ⟨ha,sub b hb⟩
      · intro i hi
        obtain ⟨a,ha,hp,uniq⟩ := hg.2 i hi
        exact ⟨a,sub a ha,hp,uniq⟩
    right
    refine (mem_imageM defFn1_ranM).mpr ⟨g,mem_funsM.mpr hg',?_⟩
    apply extM
    intro y
    rw [CHStage.range_iff hg]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact appM_mem hg hi
    · exact surj y
  · exact .inl (mem_pairM.mpr (.inl (eq_emptyM_iff.mpr (fun a ha => ne ⟨a,ha⟩))))

theorem funs_power {μ : M} (hμ : IsInfCardinalM μ) (H : M)
    (h : CardLeM H (cardM (powersetM μ))) :
    CardLeM (funsM μ H) (cardM (powersetM μ)) := by
  have he := cardM_cardEq (powersetM μ)
  exact cardLeM_trans (CHStage.funs_mono (cardLeM_trans h (cardLeM_of_cardEqM he)))
    (cardLeM_trans (CHStage.funs_powerset_code μ μ)
      (cardLeM_trans (CHStage.powerset_mono
        (cardLeM_prod hμ (cardLeM_refl _) (cardLeM_refl _)))
        (cardLeM_of_cardEqM (cardEqM_symm he))))

#print axioms smallSub_bound
#print axioms funs_power
end E949.Prep
