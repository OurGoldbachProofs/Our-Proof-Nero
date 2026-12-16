import Mathlib

namespace Q484.Crystal

variable (k : Type*) [Field k] {D : Type*} [CommRing D] [Algebra k D] [Module.Finite k D]

include k in
theorem trace_away_surj (s : D) (A : Type*) [CommRing A] [Algebra D A]
    [IsLocalization.Away s A] : Function.Surjective (algebraMap D A) := by
  have : IsArtinianRing D := IsArtinianRing.of_finite k D
  exact IsArtinianRing.localization_surjective (Submonoid.powers s) A

include k in
theorem trace_away_coords (s : D) {A : Type*} [CommRing A] [Algebra D A]
    [IsLocalization.Away s A] {ι : Type*} (x : ι → A) :
    ∃ y : ι → D, ∀ i, algebraMap D A (y i) = x i := by
  choose y hy using fun i => trace_away_surj k s A (x i)
  exact ⟨y,hy⟩

end Q484.Crystal
