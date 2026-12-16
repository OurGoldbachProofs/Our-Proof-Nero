import Q484.Spectral.LatticeChamberChoice

namespace Q484.Spectral
noncomputable section
open scoped Classical

variable {r R : ℕ} (x : Fin r → ℝ × ℝ)
    (g h : (ℝ × ℝ) →ₗ[ℝ] ℝ)

def directionWalls : Finset (ℝ × ℝ) :=
  (Finset.univ.filter (fun p : Fin r × Fin r => p.1 ≠ p.2)).image
    (fun p => x p.1 - x p.2)

theorem directionWalls_mem {i j : Fin r} (hij : i ≠ j) :
    x i - x j ∈ directionWalls x :=
  Finset.mem_image.mpr ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩

theorem directionWalls_ne_zero (hx : Function.Injective x) :
    ∀ v ∈ directionWalls x, v ≠ 0 := by
  intro v hv
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
  exact sub_ne_zero.mpr (hx.ne (Finset.mem_filter.mp hp).2)

theorem directionProjection_injective (hg : ∀ v ∈ directionWalls x, g v ≠ 0) :
    Function.Injective (fun j => g (x j)) := by
  intro i j he
  by_contra hij
  apply hg _ (directionWalls_mem x hij)
  rw [map_sub, sub_eq_zero]
  exact he

theorem directionProjection_order
    (hs : ∀ v ∈ directionWalls x, g v < 0 ↔ h v < 0) :
    ∀ i j, g (x i) < g (x j) ↔ h (x i) < h (x j) := by
  intro i j
  by_cases hij : i = j
  · subst j
    simp
  · simpa only [map_sub, sub_neg] using hs _ (directionWalls_mem x hij)

variable {A : Type*} (P : A → FixedPorts r R)

theorem directionPortChoice (hne : ∀ a, (P a).sites.Nonempty)
    (hg : ∀ v ∈ directionWalls x, g v ≠ 0) :
    Nonempty (PortChoice P (fun j => g (x j))) :=
  latticeChamberChoice P _ hne (directionProjection_injective x g hg)

theorem directionPortChoice_star
    (c : PortChoice P (fun j => g (x j))) (d : PortChoice P (fun j => h (x j)))
    (hs : ∀ v ∈ directionWalls x, g v < 0 ↔ h v < 0) :
    c.star = d.star :=
  c.star_eq_of_order d (directionProjection_order x g h hs)

end
end Q484.Spectral
