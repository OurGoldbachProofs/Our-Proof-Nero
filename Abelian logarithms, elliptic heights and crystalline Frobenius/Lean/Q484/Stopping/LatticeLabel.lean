import Q484.Stopping.LatticeFrequency
import Q484.Stopping.LatticeEval
import Q484.Stopping.Labels

namespace Q484.Stopping

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem lattice_label (s : Finset ℤ) (C : ℤ → Submodule ℤ (κ → ℤ))
    (hC : ∀ l ∈ s, ∀ v : κ → ℤ, l • v ∈ C l)
    (d : κ → ℤ) (e : κ) {q N : ℤ} (hN : 0 < N) (hq : 0 < q)
    (hs : 0 < ∏ l ∈ s, l) (hd : ∀ i, |d i| < N)
    (ht : ∀ v : κ → ℤ, q ∣ v e → (∀ l ∈ s, v ∈ C l) → N ∣ ∑ i, d i * v i)
    (h : κ → ℂ) (he : h e ≠ 0) (L : ℕ) (hL : (L : ℤ) = ∏ l ∈ s, l) :
    ∃ j : ℤ, ∃ f ∈ frequencyLabels κ L, integralForm ℂ d h =
      (N : ℂ) * h e / L * ((j : ℂ) / q + integralForm ℂ f h / h e) := by
  obtain ⟨j, f, _, _, hb, hdf⟩ := lattice_frequency_coordinates s C hC d e hN hq hs hd ht
  refine ⟨j, f, (mem_frequencyLabels κ L f).mpr ?_, ?_⟩
  · rw [hL]
    exact hb
  · have hx := lattice_eval d f e h hq.ne' hs.ne' he hdf
    rw [← hL, Int.cast_natCast] at hx
    exact hx

end Q484.Stopping
