import Q473Plus.Exact.Restriction
namespace Q473Plus.Exact
variable {K G V I : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ρ : G →* Module.End K V)

theorem stable_complement (W : I → Submodule K V) (cover : ⨆ i, W i = ⊤)
    (simple : ∀ i, simpleUnder ρ ⊤ (W i)) (P : Submodule K V)
    (st : stableUnder ρ ⊤ P) :
    ∃ Q : Submodule K V, stableUnder ρ ⊤ Q ∧ IsCompl P Q := by
  let S := {Q : Submodule K V | stableUnder ρ ⊤ Q ∧ Disjoint P Q}
  have bot : ⊥ ∈ S := ⟨fun g _ => by rw [Submodule.map_bot],disjoint_bot_right⟩
  obtain ⟨Q,⟨sq,dq⟩,maximal⟩ := wellFounded_gt.has_min S ⟨⊥,bot⟩
  refine ⟨Q,sq,dq,?_⟩
  rw [codisjoint_iff_le_sup,← cover,iSup_le_iff]
  have sup {A B : Submodule K V} (a : stableUnder ρ ⊤ A) (b : stableUnder ρ ⊤ B) :
      stableUnder ρ ⊤ (A ⊔ B) := by
    intro g hg
    rw [Submodule.map_sup]
    exact sup_le_sup (a g hg) (b g hg)
  intro i
  by_contra h
  have d : Disjoint (P ⊔ Q) (W i) := by
    rw [disjoint_iff]
    by_contra ne
    apply h
    apply le_trans ((simple i).2.2 _ inf_le_right ne ?_) inf_le_left
    intro g hg
    exact le_inf ((Submodule.map_mono inf_le_left).trans (sup st sq g hg))
      ((Submodule.map_mono inf_le_right).trans ((simple i).2.1 g hg))
  have m : Q ⊔ W i ∈ S := ⟨sup sq (simple i).2.1,
    Disjoint.disjoint_sup_right_of_disjoint_sup_left dq d⟩
  apply maximal _ m
  exact lt_of_le_not_ge le_sup_left (fun he => h (le_trans le_sup_right (he.trans le_sup_right)))
end Q473Plus.Exact
