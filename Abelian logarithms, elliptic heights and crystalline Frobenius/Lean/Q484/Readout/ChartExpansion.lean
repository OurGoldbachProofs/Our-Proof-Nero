import Q484.Readout.ChartCost

namespace Q484.Readout
open Q484.Arch Q484.Smooth MvPolynomial
open scoped NumberField

variable {F σ X Y : Type*} [Field F] [NumberField F] [DecidableEq X] {d : ℕ}
    (S : Finset (Fin d → ℕ)) (e : Y ≃ X × ↥S) (p : Equiv.Perm X)
    (G : X → (σ →₀ ℕ) → (Fin d → ℕ) → F)

theorem chartExpansion (q : MvPolynomial σ F) (y x : Y) :
    shiftedJet S e p (fun t k => ∑ j ∈ q.support, q.coeff j * G t j k) y x =
      ∑ j ∈ q.support, q.coeff j * shiftedJet S e p (fun t => G t j) y x := by
  simp only [shiftedJet, Matrix.of_apply]
  split <;> simp_all

theorem chartExpansion_den (I : Ideal (𝓞 F)) (j : σ →₀ ℕ)
    (hd : ∀ t (k l : ↥S), l.val ≤ k.val → IdealClears I (G t j (k.val - l.val)))
    (y x : Y) : IdealClears I (shiftedJet S e p (fun t => G t j) y x) := by
  rw [shiftedJet, Matrix.of_apply]
  split
  · next h => exact hd _ _ _ h.2
  · exact fun _ _ => ⟨0, by simp⟩

theorem chartExpansion_bound (τ : F →+* ℂ) (j : σ →₀ ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hg : ∀ t (k l : ↥S), l.val ≤ k.val → ‖τ (G t j (k.val - l.val))‖ ≤ H)
    (y x : Y) : ‖τ (shiftedJet S e p (fun t => G t j) y x)‖ ≤ H := by
  rw [shiftedJet, Matrix.of_apply]
  split
  · next h => exact hg _ _ _ h.2
  · simpa only [map_zero, norm_zero] using hH

end Q484.Readout
