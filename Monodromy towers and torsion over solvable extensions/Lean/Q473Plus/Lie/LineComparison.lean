import Q473Plus.Lie.ComparisonGroup
namespace Q473Plus.Lie
variable {G H K V : Type} [Group G] [Group H] [Field K] [AddCommGroup V] [Module K V]

def lineGroup (ρ : G →* Module.End K V) (x : V) : Subgroup G where
  carrier := {g | ∃ c : K, c ≠ 0 ∧ ρ g x = c • x}
  one_mem' := ⟨1,one_ne_zero,by simp⟩
  mul_mem' := by
    rintro g h ⟨c,hc,ec⟩ ⟨b,hb,eb⟩
    refine ⟨b*c,mul_ne_zero hb hc,?_⟩
    rw [map_mul,mul_apply_eq_comp,eb,map_smul,ec,mul_smul]
  inv_mem' := by
    rintro g ⟨c,hc,ec⟩
    refine ⟨c⁻¹,inv_ne_zero hc,?_⟩
    have e : c • ρ g⁻¹ x = x := by
      rw [← map_smul,← ec,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one]
      rfl
    exact (inv_smul_smul₀ hc (ρ g⁻¹ x)).symm.trans (congrArg (c⁻¹ • ·) e)

theorem no_comparison_line (π : G →* H) (U D : Subgroup G) (sub : U ≤ D)
    (ρ : G →* Module.End K V)
    (forbid : ∀ W : Subgroup G, W ≤ D → W.map π = U.map π →
      ∀ x : V, x ≠ 0 → ¬ ∀ g ∈ W, ∃ c : K, ρ g x = c • x)
    (x : V) (hx : x ≠ 0)
    (near : ∀ g ∈ U, ∃ z ∈ D, π z = π g ∧ ∃ c : K, ρ z x = c • x) : False := by
  have hs : ∀ g ∈ U, ∃ z ∈ D, z ∈ lineGroup ρ x ∧ π z = π g := by
    intro g hg
    obtain ⟨z,hz,e,c,ec⟩ := near g hg
    refine ⟨z,hz,⟨c,?_,ec⟩,e⟩
    rintro rfl
    apply hx
    calc
      x = ρ z⁻¹ (ρ z x) := by rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one]; rfl
      _ = 0 := by rw [ec,zero_smul,map_zero]
  obtain ⟨W,hD,hL,eq⟩ := comparison_group π U D sub (lineGroup ρ x) hs
  apply forbid W hD eq x hx
  intro g hg
  obtain ⟨c,_,ec⟩ := hL hg
  exact ⟨c,ec⟩
end Q473Plus.Lie
