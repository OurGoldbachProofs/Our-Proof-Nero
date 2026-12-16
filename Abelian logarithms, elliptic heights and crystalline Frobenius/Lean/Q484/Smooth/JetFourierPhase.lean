import Q484.Stopping.Fourier

namespace Q484.Smooth
open Q484.Stopping

variable {G C K : Type*} [Group G] [Fintype G] [Fintype C] [Field K]

noncomputable def jetFourierPhase (χ : C → G →* Kˣ) (v : C → K) : Matrix G G K :=
  Matrix.of fun b a => ∑ c, (χ c b : K) * v c * (Fintype.card G : K)⁻¹ * (χ c a : K)⁻¹

theorem jetFourierPhase_eigen [CharZero K]
    (χ : C → G →* Kˣ) (hχ : Function.Injective χ) (v : C → K) (b : G) (d : C) :
    (∑ a, jetFourierPhase χ v b a * (χ d a : K)) = v d * (χ d b : K) := by
  classical
  simp only [jetFourierPhase, Matrix.of_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_eq_single d]
  · have hn : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hn, mul_comm]
  · intro c _ hcd
    rw [fourierJet_orthogonality (χ c) (χ d) (hχ.ne hcd)]
    simp
  · simp

theorem jetFourierPhase_map [CharZero K] {F : Type*}
    (τ : K →+* ℂ) (χ : C → G →* Kˣ) (hχ : Function.Injective χ) (v : C → K)
    (U : Matrix G F ℂ) (p : F → C) (hU : ∀ b f, U b f = τ (χ (p f) b : K))
    (b : G) (f : F) :
    ((jetFourierPhase χ v).map τ * U) b f = τ (v (p f)) * U b f := by
  simp only [Matrix.mul_apply, Matrix.map_apply, hU, ← map_mul, ← map_sum]
  rw [jetFourierPhase_eigen χ hχ v b (p f)]

end Q484.Smooth
