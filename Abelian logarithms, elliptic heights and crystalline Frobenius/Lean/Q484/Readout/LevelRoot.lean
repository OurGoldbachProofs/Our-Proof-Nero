import Q484.Readout.OrbitTower

namespace Q484.Readout

theorem levelRoot {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [Algebra Ω ℂ] [IsAlgClosed Ω]
    (L : IntermediateField K Ω) (N : ℕ) [NeZero N]
    (hroot : ∀ z : Ω, z ^ N = 1 → z ∈ L) :
    ∃ ζ : L, IsPrimitiveRoot ζ N ∧
      towerEmbedding L ζ = Complex.exp (2 * Real.pi * Complex.I / N) ∧
      ∀ g : L ≃ₐ[K] L, ∃ κ : (ZMod N)ˣ, g ζ = ζ ^ (κ : ZMod N).val := by
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω N
  let u : L := ⟨w, hroot w hw.pow_eq_one⟩
  have hu : IsPrimitiveRoot (algebraMap Ω ℂ w) N :=
    hw.map_of_injective (algebraMap Ω ℂ).injective
  have ht : IsPrimitiveRoot (towerEmbedding L u) N := hu
  have hc := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  obtain ⟨i, _, hi⟩ := ht.eq_pow_of_pow_eq_one hc.pow_eq_one
  have he := (map_pow (towerEmbedding L) u i).trans hi
  have hp : IsPrimitiveRoot (u ^ i) N := by
    apply IsPrimitiveRoot.of_map_of_injective (f := towerEmbedding L) _ (towerEmbedding L).injective
    rw [he]
    exact hc
  exact ⟨u^i, hp, he, fun g => ⟨hp.autToPow K g, (hp.autToPow_spec K g).symm⟩⟩

end Q484.Readout
