import Q484.Spectral.LatticeChamberChoice

namespace Q484.Tensor
open Q484.Spectral
noncomputable section
open scoped Classical

variable {S J : Type} [Fintype S] {r : ℕ} (R : ℕ) (e : S ↪ Fin r)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j))

def originalPorts (j : J) : FixedPorts r R where
  m := Fintype.card (A j)
  positive := ⟨(ha j).ne'⟩
  sites := (support j).toFinset.image e
  cell := fun _ _ _ => Equiv.refl _
  check := fun _ _ _ => Equiv.refl _

theorem originalPorts_m (j : J) :
    (originalPorts R e support A ha j).m = Fintype.card (A j) := rfl

theorem originalPorts_site (j : J) (s : Fin r) :
    s ∈ (originalPorts R e support A ha j).sites ↔ ∃ i ∈ support j, e i = s := by
  simp only [originalPorts, Finset.mem_image, Set.mem_toFinset]

theorem originalPorts_mem (j : J) (i : S) :
    e i ∈ (originalPorts R e support A ha j).sites ↔ i ∈ support j := by
  rw [originalPorts_site]
  constructor
  · rintro ⟨a, h, he⟩
    exact e.injective he ▸ h
  · exact fun h => ⟨i, h, rfl⟩

theorem originalPorts_range (j : J) :
    (↑(originalPorts R e support A ha j).sites : Set (Fin r)) ⊆ Set.range e := by
  intro s hs
  obtain ⟨i, _, hi⟩ := (originalPorts_site R e support A ha j s).mp hs
  exact ⟨i, hi⟩

theorem originalPorts_coordinates (p : S → ℝ × ℝ) (x : Fin r → ℝ × ℝ)
    (hx : ∀ i, x (e i) = p i) (j : J) :
    x '' (↑(originalPorts R e support A ha j).sites : Set (Fin r)) = p '' support j := by
  ext y
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨i, hi, rfl⟩ := (originalPorts_site R e support A ha j s).mp hs
    exact ⟨i, hi, (hx i).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨e i, (originalPorts_mem R e support A ha j i).mpr hi, hx i⟩

variable (hs : ∀ j, (support j).Nonempty)
include hs in
theorem originalPorts_nonempty (j : J) :
    (originalPorts R e support A ha j).sites.Nonempty := by
  obtain ⟨i, hi⟩ := hs j
  exact ⟨e i, (originalPorts_mem R e support A ha j i).mpr hi⟩

def originalPortChoice (g : Fin r → ℝ) (hg : Function.Injective g) :
    PortChoice (originalPorts R e support A ha) g :=
  Classical.choice (latticeChamberChoice _ g (originalPorts_nonempty R e support A ha hs) hg)

end
end Q484.Tensor
