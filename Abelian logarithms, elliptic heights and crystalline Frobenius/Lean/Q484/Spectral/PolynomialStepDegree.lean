import Q484.Spectral.PolynomialStep
import Q484.Spectral.WeightedChain

namespace Q484.Spectral
open Polynomial
open scoped Classical

variable {C H : Type} {r s d t : ℕ}

theorem polynomialStep_degree {U : Matrix H H GaussianInt[X]}
    {P : Matrix (C × H) (Fin r) GaussianInt[X]}
    {Q : Matrix (Fin r) (C × H) GaussianInt[X]}
    {a b c : ℕ} (hu : entryDegreeLE U a) (hp : entryDegreeLE P b)
    (hq : entryDegreeLE Q c) :
    entryDegreeLE (polynomialStep U P Q) (max a (b + c)) := by
  intro u v
  unfold polynomialStep
  rw [Matrix.of_apply]
  refine (natDegree_add_le _ _).trans (max_le_max ?_ (entryDegree_mul hp hq u v))
  split
  · exact hu _ _
  · simp

variable {J : Type*} [Fintype J] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem weightedChain_sum_degree (q : J → GaussianInt[X])
    (M : J → (Fin s → Fin 2) → ℕ → Matrix ι ι GaussianInt[X])
    (L : J → Matrix (EndIndex s d) ι GaussianInt[X])
    (R : J → Matrix ι (EndIndex s d) GaussianInt[X])
    (n l m b : ℕ) (hq : ∀ j, (q j).natDegree ≤ n)
    (hM : ∀ j w i, i < s → entryDegreeLE (M j w i) m)
    (hL : ∀ j, entryDegreeLE (L j) l) (hR : ∀ j, entryDegreeLE (R j) b)
    (y : ChainEntries s d t) :
    (∑ j, weightedChain (q j) (M j) (L j) (R j) y).natDegree ≤ n + t * (l+s*m+b) := by
  suffices ∀ S : Finset J, (∑ j ∈ S, weightedChain (q j) (M j) (L j) (R j) y).natDegree ≤
      n + t * (l+s*m+b) from this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.sum_insert hj]
    refine (natDegree_add_le _ _).trans (max_le ?_ ih)
    exact (weightedChain_degree (q j) (M j) (L j) (R j) l m b (hM j)
      (hL j) (hR j) y).trans (Nat.add_le_add_right (hq j) _)

variable [Fintype C] [Fintype H] [DecidableEq C] [DecidableEq H]

theorem polynomialStep_sum_degree (q : J → GaussianInt[X])
    (U : J → (Fin s → Fin 2) → ℕ → Matrix H H GaussianInt[X])
    (P : J → (Fin s → Fin 2) → ℕ → Matrix (C × H) (Fin r) GaussianInt[X])
    (Q : J → (Fin s → Fin 2) → ℕ → Matrix (Fin r) (C × H) GaussianInt[X])
    (L : J → Matrix (EndIndex s d) (C × H) GaussianInt[X])
    (R : J → Matrix (C × H) (EndIndex s d) GaussianInt[X])
    (B : ℕ) (hq : ∀ j, (q j).natDegree ≤ B)
    (hu : ∀ j w i, i < s → entryDegreeLE (U j w i) B)
    (hp : ∀ j w i, i < s → entryDegreeLE (P j w i) B)
    (hv : ∀ j w i, i < s → entryDegreeLE (Q j w i) B)
    (hl : ∀ j, entryDegreeLE (L j) B) (hr : ∀ j, entryDegreeLE (R j) B)
    (y : ChainEntries s d t) :
    (∑ j, weightedChain (q j) (fun w i => polynomialStep (U j w i) (P j w i) (Q j w i))
      (L j) (R j) y).natDegree ≤ B * (1 + t * (2 + 2*s)) := by
  have he : B * (1 + t * (2 + 2*s)) = B + t * (B + s * max B (B + B) + B) := by
    rw [max_eq_right (by omega : B ≤ B + B)]
    ring
  rw [he]
  exact weightedChain_sum_degree q
    (fun j w i => polynomialStep (U j w i) (P j w i) (Q j w i)) L R B B _ B hq
    (fun j w i hi => polynomialStep_degree (hu j w i hi) (hp j w i hi) (hv j w i hi))
    hl hr y

end Q484.Spectral
