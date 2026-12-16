import Mathlib

namespace Q484.Rank
open Filter Topology

variable (p : ℕ) [Fact p.Prime] {R ρ : Type*} [CommRing R] [Fintype ρ]
    (augmentation : R →+* ℚ)
    (g : R →+* Germ (𝓝 (0 : ρ → ℚ_[p])) ℚ_[p])
    (f : R → (ρ → ℚ_[p]) → ℚ_[p])
    (hrep : ∀ a, (↑(f a) : Germ (𝓝 (0 : ρ → ℚ_[p])) ℚ_[p]) = g a)
    (hzero : ∀ a, f a 0 = algebraMap ℚ ℚ_[p] (augmentation a))
    (hd : ∀ a, DifferentiableAt ℚ_[p] (f a) 0)
    (v : ρ → ℚ_[p]) (a b : R)

include hrep hd in
theorem germ_fderiv_add :
    fderiv ℚ_[p] (f (a + b)) 0 v =
      fderiv ℚ_[p] (f a) 0 v + fderiv ℚ_[p] (f b) 0 v := by
  have he : f (a + b) =ᶠ[𝓝 0] f a + f b := by
    apply Germ.coe_eq.mp
    rw [hrep, map_add, ← hrep, ← hrep]
    rfl
  rw [he.fderiv_eq, fderiv_add (hd a) (hd b)]
  rfl

include hrep hzero hd in
theorem germ_fderiv_mul :
    fderiv ℚ_[p] (f (a * b)) 0 v =
      algebraMap ℚ ℚ_[p] (augmentation a) * fderiv ℚ_[p] (f b) 0 v +
      algebraMap ℚ ℚ_[p] (augmentation b) * fderiv ℚ_[p] (f a) 0 v := by
  have he : f (a * b) =ᶠ[𝓝 0] f a * f b := by
    apply Germ.coe_eq.mp
    rw [hrep, map_mul, ← hrep, ← hrep]
    rfl
  rw [he.fderiv_eq, fderiv_mul (hd a) (hd b)]
  simp [hzero, mul_comm, add_comm]

end Q484.Rank
