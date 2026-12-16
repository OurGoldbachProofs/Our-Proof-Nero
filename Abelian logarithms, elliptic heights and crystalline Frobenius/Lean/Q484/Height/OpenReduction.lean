import Mathlib

namespace Q484.Height
open Filter Topology

variable {ι Γ : Type*} {G : ι → Type*} [Group Γ]
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]

/-- Open image supplies every element supported at a single place,
outside a common finite exceptional set. -/
theorem open_image_single (ρ : Γ →* (∀ i, G i))
    (ho : IsOpen (Set.range ρ)) :
    ∀ᶠ i in cofinite, ∀ x : ∀ j, G j, (∀ j, j ≠ i → x j = 1) → x ∈ Set.range ρ := by
  classical
  by_contra h
  let bad (i : ι) (x : ∀ j, G j) :=
    (∀ j, j ≠ i → x j = 1) ∧ x ∉ Set.range ρ
  have pick : ∀ i, ∃ x : ∀ j, G j, (∀ j, j ≠ i → x j = 1) ∧
      ((∃ y, bad i y) → x ∉ Set.range ρ) := by
    intro i
    by_cases hi : ∃ y, bad i y
    · obtain ⟨y,hy,hn⟩ := hi
      exact ⟨y,hy,fun _ => hn⟩
    · exact ⟨1,fun _ _ => rfl,fun he => (hi he).elim⟩
  choose x hx hn using pick
  have ht : Tendsto x cofinite (𝓝 1) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_const_nhds.congr'
    have hj : ∀ᶠ i in cofinite, i ≠ j := by
      change {i : ι | ¬ i ≠ j}.Finite
      simpa using Set.finite_singleton j
    filter_upwards [hj] with i hi
    exact (hx i j (Ne.symm hi)).symm
  apply h
  filter_upwards [ht.eventually (ho.mem_nhds (show (1 : ∀ i, G i) ∈ Set.range ρ from
    ⟨1,map_one ρ⟩))] with i hi
  intro y hy
  by_contra hne
  exact hn i ⟨y,hy,hne⟩ hi

theorem open_image_surjective (ρ : Γ →* (∀ i, G i))
    (ho : IsOpen (Set.range ρ)) :
    ∀ᶠ i in cofinite, Function.Surjective (fun γ => ρ γ i) := by
  classical
  filter_upwards [open_image_single ρ ho] with i hi
  intro y
  obtain ⟨γ,hγ⟩ := hi (Function.update 1 i y) (fun j hj => by
    rw [Function.update_of_ne hj]; rfl)
  exact ⟨γ,by simp [hγ]⟩

theorem open_image_reduction {H : ι → Type*} (ρ : Γ →* (∀ i, G i))
    (ho : IsOpen (Set.range ρ)) (red : ∀ i, G i → H i)
    (hr : ∀ i, Function.Surjective (red i)) :
    ∀ᶠ i in cofinite, Function.Surjective (fun γ => red i (ρ γ i)) := by
  filter_upwards [open_image_surjective ρ ho] with i hi
  exact (hr i).comp hi

end Q484.Height

