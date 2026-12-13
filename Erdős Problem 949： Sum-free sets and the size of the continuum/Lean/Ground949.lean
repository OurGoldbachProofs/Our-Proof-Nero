import Erdos1127.Constructible.CH
open FirstOrder FirstOrder.Language Erdos1127 Cardinal
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Constructible
open scoped FirstOrder Cardinal
namespace E949
/-- Downward reflection from L in the canonical well-founded universe. -/
theorem ground :
    ∃ (N : Type) (_ : L_ZFC.Structure N), Countable N ∧ Nonempty N ∧ N ⊨ ZFC ∧
      N ⊨ CH_sentence ∧ WellFounded (L_ZFC.Mem (M := N)) := by
  let T := insert CH_sentence ZFC
  let U := LModel ZFSet.{0}
  have hu : U ⊨ ZFC := LModel_models_ZFC
  have ht : U ⊨ T := by
    rw [Theory.model_iff]
    intro φ h
    rcases h with rfl|h
    · exact LModel_models_CH
    · exact Theory.realize_sentence_of_mem ZFC h
  have inf : Infinite U := infinite_of_models_ZFC U
  have hcardL : L_ZFC.card ≤ ℵ₀ := by
    simp only [Language.card,Language.Symbols,L_ZFC,Cardinal.mk_sum,Cardinal.mk_sigma,Cardinal.lift_id]
    have hfn : Cardinal.sum (fun _ : ℕ => #(PEmpty : Type 0)) = 0 := by simp
    rw [hfn,zero_add]
    refine le_trans (b := Cardinal.sum (fun _ : ℕ => (1 : Cardinal.{0}))) ?_ (by simp [Cardinal.sum_const])
    apply Cardinal.sum_le_sum
    intro n
    match n with
    | 0 | 1 | 2 | _+3 => simp
  obtain ⟨N,⟨e⟩,hc⟩ := exists_elementaryEmbedding_card_eq_of_le L_ZFC U (ℵ₀ : Cardinal.{0})
    le_rfl (by simpa using hcardL) (by simpa using Cardinal.aleph0_le_mk U)
  have hn := (e.theory_model_iff T).mpr ht
  have hz := (e.theory_model_iff ZFC).mpr hu
  have hne : Infinite N := infinite_of_models_ZFC N
  refine ⟨N,inferInstance,Cardinal.mk_le_aleph0_iff.mp hc.le,inferInstance,hz,
    Theory.realize_sentence_of_mem T (Set.mem_insert _ _),?_⟩
  apply Subrelation.wf _ (InvImage.wf (fun n : N => (e n).val) ZFSet.mem_wf)
  intro x y h
  have hm := (e.map_rel L_ZFC.memRel ![x,y]).mpr h
  exact hm
#print axioms ground
end E949

