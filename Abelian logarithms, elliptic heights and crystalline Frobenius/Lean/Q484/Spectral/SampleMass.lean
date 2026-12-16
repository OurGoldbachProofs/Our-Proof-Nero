import Q484.Spectral.GaussianMass
import Q484.Spectral.WeightedChain

namespace Q484.Spectral
open Polynomial Finset
open scoped Classical

variable {s d t : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem weightedChain_mass (q : GaussianInt[X])
    (M : (Fin s → Fin 2) → ℕ → Matrix ι ι GaussianInt[X])
    (L : Matrix (EndIndex s d) ι GaussianInt[X]) (R : Matrix ι (EndIndex s d) GaussianInt[X])
    (B : ℝ) (hb : 0 ≤ B)
    (hM : ∀ w j, j < s → ∀ a b, gaussianMass (M w j a b) ≤ B)
    (hL : ∀ i j, gaussianMass (L i j) ≤ B) (hR : ∀ i j, gaussianMass (R i j) ≤ B)
    (y : ChainEntries s d t) :
    gaussianMass (weightedChain q M L R y) ≤
      gaussianMass q * (((Fintype.card ι : ℝ) * B) ^ (s + 2)) ^ t := by
  unfold weightedChain
  refine (gaussianMass_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (gaussianMass_nonneg q))
  let P := fun k => (L * polynomialChain (M ((y k).1 0)) s * R)
    ((y k).1 2, (y k).2 1) ((y k).1 1, (y k).2 0)
  have hp (k : Fin t) : gaussianMass (P k) ≤ ((Fintype.card ι : ℝ) * B) ^ (s + 2) := by
    have hc := gaussianMass_chain (M ((y k).1 0)) s B (hM _)
    have h := gaussianMass_matrix _ _ _ _ (gaussianMass_matrix _ _ _ _ hL hc) hR
    refine (h ((y k).1 2, (y k).2 1) ((y k).1 1, (y k).2 0)).trans (le_of_eq ?_)
    rw [pow_add]
    ring
  simpa only [card_univ, Fintype.card_fin] using gaussianMass_prod univ P _ (by positivity) hp

variable {J : Type*} [Fintype J]

theorem sampleGaussian_mass (p : J → ChainEntries s d t → GaussianInt[X])
    (N : ℕ) (B : J → ℝ) (hp : ∀ j y, gaussianMass (p j y) ≤ B j)
    (y : ChainEntries s d t) :
    (∑ i ∈ gaussianSupport N (∑ j, p j y),
      |(gaussianRealCoeff N (∑ j, p j y) i : ℝ)|) ≤ ∑ j, B j :=
  (gaussianReal_mass _ _).trans ((gaussianMass_sum univ (fun j => p j y)).trans
    (sum_le_sum fun j _ => hp j y))

theorem sampleWeighted_truncation (q : J → GaussianInt[X])
    (M : J → (Fin s → Fin 2) → ℕ → Matrix ι ι GaussianInt[X])
    (L : J → Matrix (EndIndex s d) ι GaussianInt[X])
    (R : J → Matrix ι (EndIndex s d) GaussianInt[X])
    (B Q : ℝ) (hb : 0 ≤ B) (hq : ∀ j, gaussianMass (q j) ≤ Q)
    (hM : ∀ j w i, i < s → ∀ a b, gaussianMass (M j w i a b) ≤ B)
    (hL : ∀ j i k, gaussianMass (L j i k) ≤ B) (hR : ∀ j i k, gaussianMass (R j i k) ≤ B)
    (N m : ℕ) :
    let P := fun y : ChainEntries s d t => ∑ j, weightedChain (q j) (M j) (L j) (R j) y
    Real.sqrt ((∑ y, (∑ i ∈ gaussianSupport N (P y),
      |(gaussianRealCoeff N (P y) i : ℝ)|) ^ 2) / (2 ^ (m + 1)) ^ 2) ≤
      Real.sqrt ((Fintype.card (ChainEntries s d t) : ℝ) *
        ((Fintype.card J : ℝ) * (Q * (((Fintype.card ι : ℝ) * B) ^ (s + 2)) ^ t)) ^ 2 /
        (2 ^ (m + 1)) ^ 2) := by
  intro P
  apply gaussianMass_truncation
  let p := fun j => weightedChain (t := t) (q j) (M j) (L j) (R j)
  have hp (j : J) (y : ChainEntries s d t) :
      gaussianMass (p j y) ≤ Q * (((Fintype.card ι : ℝ) * B) ^ (s + 2)) ^ t :=
    (weightedChain_mass (q j) (M j) (L j) (R j) B hb (hM j) (hL j) (hR j) y).trans
      (mul_le_mul_of_nonneg_right (hq j) (by positivity))
  intro y
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    sampleGaussian_mass p N (fun _ => Q * (((Fintype.card ι : ℝ) * B) ^ (s + 2)) ^ t) hp y

end Q484.Spectral
