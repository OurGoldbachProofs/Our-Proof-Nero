import Q484.Readout.LevelRoot
namespace Q484.Upper
open Q484.Readout Q484.Quant
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
  [Algebra K Ω] [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]

theorem registerOrbitRoot (L : IntermediateField K Ω) [NumberField L]
    {N : ℕ} [NeZero N] (ζ : L) (hζ : IsPrimitiveRoot ζ N)
    (hτ : conjugateEmbedding K L Ω 1 ζ = Complex.exp (2 * Real.pi * Complex.I / N)) :
    (conjugateEmbedding K L Ω 1).toRingHom = (towerEmbedding L).toRingHom ∧
    towerEmbedding L ζ = Complex.exp (2 * Real.pi * Complex.I / N) ∧
    ∀ g : L ≃ₐ[K] L, (conjugateEmbedding K L Ω g).toRingHom =
      (orbitEmbedding (towerEmbedding L) g).toRingHom ∧
      ∃ κ : (ZMod N)ˣ, g ζ = ζ ^ (κ : ZMod N).val ∧
        conjugateEmbedding K L Ω g ζ = Complex.exp (2 * Real.pi * Complex.I / N) ^ (κ : ZMod N).val := by
  have he : (conjugateEmbedding K L Ω 1).toRingHom = (towerEmbedding L).toRingHom := by
    ext x
    rfl
  have ht : towerEmbedding L ζ = Complex.exp (2 * Real.pi * Complex.I / N) := hτ
  refine ⟨he,ht,fun g => ⟨?_,hζ.autToPow K g,(hζ.autToPow_spec K g).symm,?_⟩⟩
  · rw [towerEmbedding_orbit]
    rfl
  · change towerEmbedding L (g ζ) = _
    rw [← hζ.autToPow_spec K g, map_pow, ht]
end Q484.Upper
