import Q484.Spectral.SweepRegroup

namespace Q484.Spectral
open Finset
noncomputable section
variable {n : ℕ} {I : Type} (s : Finset I) (c : I → ℤ)
    (E Z G : I → Fin n → ℝ)

def maskedEntry (e : Finset (Fin n)) : ℝ :=
  ∑ i ∈ s, (c i : ℝ) * ((∏ j ∈ e, E i j) * ∏ j ∈ eᶜ, (Z i j + G i j))

theorem sweepSignedTail (l : ℝ) :
    (∑ i ∈ s, (c i : ℝ) * sweepETail l (E i) (Z i) (G i)) =
      ∑ j ∈ (range (n+1)).filter (fun j : ℕ => l*n < (j : ℝ)),
        ∑ e ∈ powersetCard j (univ : Finset (Fin n)), maskedEntry s c E Z G e := by
  simp only [sweepETail_regroup, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- The common choice made from mean square controls the very same
signed sum that carries the denominator and congruence estimates. -/
theorem sweepEntryErrors (l u : ℝ) (b q : ℕ) (hu : 0 ≤ u * q - (1 - u) * b)
    (he : ∀ i ∈ s, ∀ j, ∃ a : ℤ, E i j = (a : ℝ) / 2 ^ b)
    (hz : ∀ i ∈ s, ∀ j, ∃ a : ℤ, Z i j = (a : ℝ) / 2 ^ b)
    (hg : ∀ i ∈ s, ∀ j, ∃ a : ℤ, G i j = 2 ^ q * (a : ℝ))
    {Ω ι κ : Type} (V : Finset (Fin n) → Ω → Matrix ι κ ℂ) (w : Ω) (x : ι) (y : κ)
    (matchV : ∀ e, V e w x y = (maskedEntry s c E Z G e : ℂ))
    (B : ℝ) (small : ‖sweepTail l V w x y‖ ≤ B) :
    ∃ p z : ℤ, (∑ i ∈ s, (c i : ℝ) * ∏ j, (E i j + (Z i j + G i j))) =
      (∑ i ∈ s, (c i : ℝ) * sweepKept l u (E i) (Z i) (G i)) +
        2 ^ ⌈(u * q - (1 - u) * b) * n⌉₊ * (p : ℝ) + (z : ℝ) / 2 ^ (b * n) ∧
      |(z : ℝ) / 2 ^ (b * n)| ≤ B := by
  obtain ⟨hs, ⟨p,hp⟩, ⟨z,hz'⟩⟩ := sweep_expansion s c E Z G l u b q hu he hz hg
  refine ⟨p,z, by rw [hs,hp,hz'], ?_⟩
  rw [← hz', sweepSignedTail]
  let ev : (Ω → Matrix ι κ ℂ) →+ ℂ :=
    { toFun := fun A => A w x y
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ‖ev (sweepTail l V)‖ ≤ B at small
  have hem (e : Finset (Fin n)) : ev (V e) = (maskedEntry s c E Z G e : ℂ) := matchV e
  simpa only [sweepTail, map_sum, hem, ← Complex.ofReal_sum,
    Complex.norm_real, Real.norm_eq_abs] using small

end
end Q484.Spectral

