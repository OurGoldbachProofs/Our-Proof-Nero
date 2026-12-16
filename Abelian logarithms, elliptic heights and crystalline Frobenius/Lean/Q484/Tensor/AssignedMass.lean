import Q484.Tensor.AssignedDigits
import Q484.Spectral.SampleMass

namespace Q484.Tensor
open Q484.Spectral Polynomial

variable {Ω : Type} [Fintype Ω]

noncomputable def assignedMassBound (A : Ω → ℕ) (I H : Ω → Type)
    [∀ i, Fintype (I i)] [∀ i, Fintype (H i)]
    (ρ : Ω → ℕ) (s t : ℕ) (b k : Ω → ℕ) (W : Ω → ℝ) : ℝ :=
  ∑ i, W i * (((Fintype.card (Fin (A i) × (I i × H i)) : ℝ) *
    assignedDigitMass (ρ i) (b i) (k i)) ^ (s + 2)) ^ t

theorem endpoint_le_digitMass (ρ b k : ℕ) :
    2 * ((b+k+1 : ℕ) : ℝ) ≤ assignedDigitMass ρ b k := by
  unfold assignedDigitMass
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (by norm_num)

variable {s d t : ℕ} {A ρ : Ω → ℕ} {I H : Ω → Type}
  [∀ i, Fintype (I i)] [∀ i, Fintype (H i)]
  [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (H i)]

theorem assignedMass
    (c : (i : Ω) → Fin s → Fin 2 → Fin (A i) → Matrix (H i) (H i) GaussianInt[X])
    (P : (i : Ω) → Fin s → Fin 2 → Matrix (Fin (A i) × (I i × H i)) (Fin (ρ i)) GaussianInt[X])
    (Q : (i : Ω) → Fin s → Fin 2 → Matrix (Fin (ρ i)) (Fin (A i) × (I i × H i)) GaussianInt[X])
    (L : (i : Ω) → Matrix (EndIndex s d) (Fin (A i) × (I i × H i)) GaussianInt[X])
    (R : (i : Ω) → Matrix (Fin (A i) × (I i × H i)) (EndIndex s d) GaussianInt[X])
    (q : Ω → GaussianInt[X]) (b k : Ω → ℕ) (W : Ω → ℝ)
    (hS : ∀ i w n, n < s → ∀ x y,
      gaussianMass (assignedStation (c i) (P i) (Q i) w n x y) ≤ assignedDigitMass (ρ i) (b i) (k i))
    (hL : ∀ i x y, gaussianMass (L i x y) ≤ 2 * ((b i+k i+1 : ℕ) : ℝ))
    (hR : ∀ i x y, gaussianMass (R i x y) ≤ 2 * ((b i+k i+1 : ℕ) : ℝ))
    (hq : ∀ i, gaussianMass (q i) ≤ W i) :
    ∀ j : ChainEntries s d t,
      gaussianMass (∑ i, assignedChain (c i) (P i) (Q i) (q i) (L i) (R i) j) ≤
        assignedMassBound A I H ρ s t b k W := by
  intro j
  unfold assignedMassBound
  refine (gaussianMass_sum Finset.univ
    (fun i => assignedChain (c i) (P i) (Q i) (q i) (L i) (R i) j)).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  have he := endpoint_le_digitMass (ρ i) (b i) (k i)
  have hb : 0 ≤ assignedDigitMass (ρ i) (b i) (k i) := le_trans (by positivity) he
  exact (weightedChain_mass (q i) (assignedStation (c i) (P i) (Q i)) (L i) (R i)
    _ hb (hS i) (fun x y => (hL i x y).trans he) (fun x y => (hR i x y).trans he) j).trans
    (mul_le_mul_of_nonneg_right (hq i) (by positivity))

end Q484.Tensor
