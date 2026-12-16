import Q484.Readout.ConjugatePhase

namespace Q484.Readout
open Q484.Upper Q484.Quant Q484.Smooth
noncomputable section

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [Algebra Ω ℂ] {I Λ : Type} [Fintype I] [DecidableEq I]
    {N k : ℕ} [NeZero N]

def orbitProduct {G : Type} [Group G] (ρ : G →* CoordinateAut I N)
    (κ : (ZMod N)ˣ) (g : G) (f : Fin k → (I → ZMod N) →ₗ[ZMod N] ZMod N)
    (lift : Fin k → I → ℤ) (x : Fin k → I) : ℤ :=
  ∏ i, (((frequencyAction ρ κ g (f i) (Pi.single (x i) 1)).val : ℤ) + (N : ℤ) * lift i (x i))

theorem orbit_full_column (L : IntermediateField K Ω) [NumberField L]
    (ζ : L) (hζ : ζ ^ N = 1)
    (hz : towerEmbedding L ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    (ρ : (L ≃ₐ[K] L) →* CoordinateAut I N)
    (g : L ≃ₐ[K] L) (κ : (ZMod N)ˣ) (hg : g ζ = ζ ^ (κ : ZMod N).val)
    (f : Fin k → (I → ZMod N) →ₗ[ZMod N] ZMod N)
    (v : Λ → (Fin k → I) → ZMod N) (H : (Fin k → I) → ℂ)
    (lift : Fin k → I → ℤ) (J : ℕ) (i : Fin J × Λ) :
    let w := fun j => (κ ^ (1 - (k : ℤ))) • (orderedTensor (ZMod N) I k (ρ g) (v j))
    let x := orbitProduct ρ κ g f lift
    fullColumn J (fun j => fourierLift (finitePairing (w j))) (tangentPairing H) x i =
      orbitEmbedding (towerEmbedding L) g (ζ ^ (frequencyPair f (v i.2)).val) *
        characterJet J (∑ p, (x p : ℂ) * H p) i.1 := by
  intro w x
  rw [grid_full_column J w H x i, conjugate_phase L ζ hζ hz ρ g κ hg k f (v i.2)]
  simp only [x, orbitProduct, Int.cast_prod, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero]
  rfl

end
end Q484.Readout

