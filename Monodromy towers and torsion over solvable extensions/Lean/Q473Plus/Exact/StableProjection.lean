import Q473Plus.Exact.StableComplement
namespace Q473Plus.Exact
variable {K G V I : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ρ : G →* Module.End K V)

theorem stable_projection (W : I → Submodule K V) (cover : ⨆ i, W i = ⊤)
    (simple : ∀ i, simpleUnder ρ ⊤ (W i)) (H : Subgroup G) [hn : H.Normal] :
    ∃ P : Module.End K V, (∀ g x, P (ρ g x) = ρ g (P x)) ∧
      (∀ g ∈ H, ∀ x, ρ g (P x) = P x) ∧
      (∀ x, (∀ g ∈ H, ρ g x = x) → P x = x) := by
  let F : Submodule K V := {
    carrier := {x | ∀ g ∈ H, ρ g x = x}
    add_mem' := fun hx hy g hg => by rw [map_add,hx g hg,hy g hg]
    zero_mem' := fun g _ => map_zero _
    smul_mem' := fun c _ hx g hg => by rw [map_smul,hx g hg] }
  have st : stableUnder ρ ⊤ F := by
    rintro g _ _ ⟨x,hx,rfl⟩ h hh
    have e : h*g = g*(g⁻¹*h*g⁻¹⁻¹) := by group
    change (ρ h * ρ g) x = _
    rw [← map_mul,e,map_mul,mul_apply_eq_comp,hx _ (hn.conj_mem h hh g⁻¹)]
  obtain ⟨Q,sq,h⟩ := stable_complement ρ W cover simple F st
  let P := F.projection Q h
  have into (x : V) : P x ∈ F := Submodule.projection_apply_mem h x
  have fix (x : V) (hx : x ∈ F) : P x = x := Submodule.projection_apply_left h ⟨x,hx⟩
  refine ⟨P,?_,fun g hg x => into x g hg,fix⟩
  intro g x
  have e : ρ g (x - P x) ∈ Q := sq g trivial ⟨_,Submodule.sub_projection_mem h x,rfl⟩
  have z : P (ρ g (x - P x)) = 0 := (Submodule.projection_apply_eq_zero_iff h).mpr e
  rw [map_sub,map_sub,fix _ (st g trivial ⟨_,into x,rfl⟩)] at z
  exact sub_eq_zero.mp z
end Q473Plus.Exact
