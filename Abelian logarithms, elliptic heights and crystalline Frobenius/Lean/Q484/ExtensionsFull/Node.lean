import Q484.ExtensionsFull.Conj
import Q484.ExtensionsFull.Paired
import Q484.Quant.StationSup
import Q484.Tensor.SliceReal

namespace Q484.ExtensionsFull
open Q484.Criterion Q484.Tensor Q484.Smooth Q484.Spectral Q484.Quant Q484.Compression
open scoped Classical

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] [FiniteDimensional F K] [Algebra F ℂ]
  {Core Rep : Type} [Fintype Core] [DecidableEq Core] [Fintype Rep] [DecidableEq Rep]
  {H m N s copies digits width : ℕ} {entryBound budget tolerance : ℝ}

theorem paired_register
    (sample : Matrix (sliceWords m s × sliceEndpoint H m N s) (sliceEndpoint H m N s) K)
    (h : ∀ φ : K →ₐ[F] ℂ,
      RegisterModel Core Rep H m N s copies digits width entryBound budget tolerance
        (sample.map φ)) (σ : K →ₐ[ℚ] ℂ) (hs : pairedProlongation F σ) :
    RegisterModel Core Rep H m N s copies digits width entryBound budget tolerance
      (sample.map σ) := by
  obtain ⟨φ, rfl | rfl⟩ := hs
  · exact h φ
  · exact registerModel_conj (h φ)

abbrev ReadIndex (H m N s : ℕ) :=
  (Fin 3 → Fin (m*s) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData H m N s)))

noncomputable def readMatrix {L : Type}
    (A : Matrix (sliceWords m s × sliceEndpoint H m N s) (sliceEndpoint H m N s) L)
    (j : ReadIndex H m N s) : L :=
  let x := sliceCoords H m N s j
  A (x.1,x.2.1) x.2.2

/-- The same reindexing gives both the trace coordinates and the error norm. -/
theorem read_error
    (sample : Matrix (sliceWords m s × sliceEndpoint H m N s) (sliceEndpoint H m N s) K)
    (σ : K →ₐ[ℚ] ℂ)
    (Y : Matrix (sliceWords m s × sliceEndpoint H m N s) (sliceEndpoint H m N s) ℂ)
    (ht : 0 ≤ tolerance) (he : ∀ i j, ‖σ (sample i j) - Y i j‖ ≤ tolerance) :
    ‖readMatrix (sample.map σ) - readMatrix Y‖ ≤ tolerance := by
  apply (pi_norm_le_iff_of_nonneg ht).mpr
  intro j
  let x := sliceCoords H m N s j
  exact he (x.1,x.2.1) x.2.2

theorem read_site
    (sample : Matrix (sliceWords m s × sliceEndpoint H m N s) (sliceEndpoint H m N s) K)
    (σ : K →ₐ[ℚ] ℂ) {t : ℕ}
    (r : Fin t → Fin 3 → Fin (m*s) → Fin 2)
    (c : Fin t → Fin 2 → Fin (Fintype.card (sliceData H m N s))) :
    σ (∏ k : Fin t, readMatrix sample (r k,c k)) =
      ∏ k : Fin t, entryRead (r k) (c k) (readMatrix (sample.map σ)) := by
  rw [map_prod]
  rfl

end Q484.ExtensionsFull
