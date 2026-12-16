import Mathlib

namespace Q484.Signed

variable {Λ A B X Y : Type*} [CommRing Λ] [IsDomain Λ]
  [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B]
  [AddCommGroup X] [Module Λ X] [AddCommGroup Y] [Module Λ Y]

/-- Exactness at the middle term suffices for the torsion argument. -/
theorem ptTorsionOfAnnihilator (g : B →ₗ[Λ] X) (h : X →ₗ[Λ] Y)
    (hgh : Function.Exact g h) (hy : Module.IsTorsion Λ Y) (b : Λ)
    (hb : b ≠ 0) (kill : ∀ t, b • g t = 0) : Module.IsTorsion Λ X := by
  intro x
  obtain ⟨c, hc⟩ := @hy (h x)
  have hz : h ((c : Λ) • x) = 0 := by
    rw [map_smul]
    exact hc
  obtain ⟨t, ht⟩ := (hgh _).mp hz
  refine ⟨⟨b * (c : Λ), (nonZeroDivisors Λ).mul_mem
    (mem_nonZeroDivisors_of_ne_zero hb) c.property⟩, ?_⟩
  change (b * (c : Λ)) • x = 0
  rw [mul_smul, ← ht]
  exact kill t

omit [IsDomain Λ] in
theorem ptAnnihilate (f : A →ₗ[Λ] Λ) (g : Λ →ₗ[Λ] X)
    (hfg : Function.Exact f g) (z : A) : ∀ t, f z • g t = 0 := by
  intro t
  rw [← map_smul]
  apply (hfg _).mpr
  exact ⟨t • z, by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]⟩

/-- In the signed Poitou–Tate sequence a nonzero value of the first
functional annihilates the kernel of the last map. -/
theorem ptTorsion (f : A →ₗ[Λ] Λ) (g : Λ →ₗ[Λ] X) (h : X →ₗ[Λ] Y)
    (hfg : Function.Exact f g) (hgh : Function.Exact g h)
    (hy : Module.IsTorsion Λ Y) (z : A) (hz : f z ≠ 0) :
    Module.IsTorsion Λ X :=
  ptTorsionOfAnnihilator g h hgh hy (f z) hz (ptAnnihilate f g hfg z)

end Q484.Signed
