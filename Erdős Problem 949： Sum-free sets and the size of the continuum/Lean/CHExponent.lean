import CHSuccessor
import PowerCode
import Erdos1127.Constructible.CH
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Constructible
open scoped FirstOrder

namespace E949.CHStage
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem continuum_inf : IsInfCardinalM (cardM (powersetM (omegaM M))) := by
  have h := cardM_le_iff.mpr (cantor_cardLtM (omegaM M)).1
  rw [cardM_eq_self omegaM_isCardinal] at h
  exact ⟨cardM_isCardinal _,h⟩

theorem omega1_sub : succCardM (omegaM M) ⊆ₘ cardM (powersetM (omegaM M)) :=
  (cardLeM_iff_subM (succCardM_spec omegaM_isCardinal).1 (cardM_isCardinal _)).mp
    (cardLeM_trans succCardM_omega_le_powersetM
      (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _))))

theorem chi_bound :
    CardLeM (funsM (omegaM M) (succCardM (cardM (powersetM (omegaM M)))))
      (succCardM (cardM (powersetM (omegaM M)))) := by
  have eq := cardM_cardEq (powersetM (omegaM M))
  exact successor_bound continuum_inf (cardLeM_of_subM continuum_inf.2)
    (cardLeM_trans (funs_mono (cardLeM_of_cardEqM eq))
      (cardLeM_trans countable_real_code (cardLeM_of_cardEqM (cardEqM_symm eq))))

/-- A χ-sized reservoir coloured by countable ordinals contains an
uncountable fibre. The proof needs no external model-theoretic closure. -/
theorem abundant {W β : M}
    (seed : succCardM (cardM (powersetM (omegaM M))) ⊆ₘ W)
    {colour : M → M → M → Prop} (hc : Def3 M colour)
    (total : ∀ x, x ∈ₘ W → ∃ d, d ∈ₘ succCardM (omegaM M) ∧ colour x β d) :
    ∃ d U : M, d ∈ₘ succCardM (omegaM M) ∧ U ⊆ₘ W ∧ ¬ CardLeM U (omegaM M) ∧
      ∀ x, x ∈ₘ U → colour x β d := by
  have perm : Def3 M (fun d x b => colour x b d) :=
    Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![1,2,0] : Fin 3 → Fin 3)) hc)
  have h := Def2.of_def3_third β perm
  have hd := CH.fiber_def W h
  let U := fun d => sepM W (Def1.of_def2_left d h)
  by_contra no
  have small : ∀ d, d ∈ₘ succCardM (omegaM M) → CardLeM (U d) (omegaM M) := by
    intro d hδ
    by_contra hn
    exact no ⟨d,U d,hδ,sepM_sub _,hn,fun _ hx => ((mem_sepM _).mp hx).2⟩
  have cover : W ⊆ₘ sUnionM (imageM (succCardM (omegaM M)) hd) := by
    intro x hx
    obtain ⟨d,hδ,he⟩ := total x hx
    exact mem_sUnionM.mpr ⟨U d,(mem_imageM hd).mpr ⟨d,hδ,rfl⟩,(mem_sepM _).mpr ⟨hx,he⟩⟩
  have hs := succCardM_spec (cardM_isCardinal (powersetM (omegaM M)))
  apply not_cardLeM_of_ord_lt hs.1 hs.2.2.1
  apply cardLeM_trans (cardLeM_of_subM (subM_trans seed cover))
  apply cardLeM_sUnion continuum_inf (image_bound hd (cardLeM_of_subM omega1_sub))
  intro X hx
  obtain ⟨d,hδ,rfl⟩ := (mem_imageM hd).mp hx
  exact cardLeM_trans (small d hδ) (cardLeM_of_subM continuum_inf.2)

#print axioms chi_bound
#print axioms abundant
end E949.CHStage
