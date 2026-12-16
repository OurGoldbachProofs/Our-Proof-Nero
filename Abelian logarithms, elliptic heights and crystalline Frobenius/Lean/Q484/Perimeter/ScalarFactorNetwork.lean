import Q484.Perimeter.ScalarBinary
import Q484.Perimeter.Factor

import Q484.Perimeter.Scalar
import Q484.Spectral.HalfPerimeter

namespace Q484.Perimeter.Scalar
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]

open Q484.Spectral (cartesianLength)
open scoped Classical
noncomputable section

variable {S : Type} [Fintype S] [DecidableEq S]

private def readerSpike (a s : S) (f : s = a → 𝕜) : 𝕜 :=
  if h : s = a then f h else 1

private theorem readerSpike_prod (a : S) (f : ∀ s : S, s = a → 𝕜) :
    (∏ s, readerSpike a s (f s)) = f a rfl := by
  rw [Finset.prod_eq_single a]
  · simp [readerSpike]
  · intro s _ hs
    simp [readerSpike, hs]
  · simp

private theorem readerKeep_prod {D : Type} [DecidableEq D] {V : Set S} {x : S}
    (y : ∀ s : S, s ∈ insert x V → D) (i : D) :
    (∏ s, if ∀ h : s ∈ V, y s (Set.mem_insert_of_mem x h) = i then (1 : 𝕜) else 0) =
      if ∀ s (h : s ∈ V), y s (Set.mem_insert_of_mem x h) = i then 1 else 0 := by
  by_cases hk : ∀ s (h : s ∈ V), y s (Set.mem_insert_of_mem x h) = i
  · rw [if_pos hk]
    exact Finset.prod_eq_one fun s _ => if_pos (hk s)
  · rw [if_neg hk]
    obtain ⟨s, hs⟩ := not_forall.mp hk
    exact Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)

private theorem readerDiagonal_split {D : Type} [Fintype D] [DecidableEq D]
    {V : Set S} {a b x : S}
    (y : ∀ s : S, s ∈ insert x V → D) (z : ∀ s : S, s ∈ ({a,b} : Set S) → D) :
    fullDiagonal (𝕜 := 𝕜) (insert x V) D y * fullDiagonal {a,b} D z =
      ∑ i : D, (if ∀ s (h : s ∈ V), y s (Set.mem_insert_of_mem x h) = i
        then (1 : 𝕜) else 0) *
        (if y x (by simp) = i ∧ z a (by simp) = z b (by simp) then (1 : 𝕜) else 0) := by
  rw [Finset.sum_eq_single (y x (by simp))]
  · have hy : (∃ i : D, ∀ s (h : s ∈ insert x V), y s h = i) ↔
        ∀ s (h : s ∈ V), y s (Set.mem_insert_of_mem x h) = y x (by simp) := by
      constructor
      · rintro ⟨i, hi⟩ s h
        exact (hi s (Set.mem_insert_of_mem x h)).trans (hi x (by simp)).symm
      · intro h
        refine ⟨y x (by simp), fun s hs => ?_⟩
        rcases Set.mem_insert_iff.mp hs with rfl | hh
        · rfl
        · exact h s hh
    have hz : (∃ i : D, ∀ s (h : s ∈ ({a,b} : Set S)), z s h = i) ↔
        z a (by simp) = z b (by simp) := by
      constructor
      · rintro ⟨i, hi⟩
        exact (hi a (by simp)).trans (hi b (by simp)).symm
      · intro h
        refine ⟨z b (by simp), fun s hs => ?_⟩
        have hh : s = a ∨ s = b := by simpa using hs
        rcases hh with rfl | rfl
        · exact h
        · rfl
    simp only [fullDiagonal, hy, hz, true_and, eq_self_iff_true]
  · intro i _ hi
    simp only [Ne.symm hi, false_and, if_false, mul_zero]
  · simp

def readerValue (G : OrdinarySystem 𝕜 S) (I : Set S) (D : Type) [Fintype D] : ℝ :=
  G.value (fun s => s ∈ I → D) (fullDiagonal I D)

/-- The old shared wire is retained at all sites in V. The extra label is
read only at a,b,x, where its three local factors copy the old symbol to x
and restore the independent wire between a and b. -/
theorem reader_network_le (G : OrdinarySystem 𝕜 S) {V : Set S} {a b x : S}
    (ha : a ∈ V) (hb : b ∈ V) (_hx : x ∉ V) (_hab : a ≠ b) (m q : ℕ) :
    readerValue G (insert x V) (Fin m → Fin q) *
      readerValue G {a,b} (Fin m → Fin q) ≤
    readerValue G V (Fin m → Fin q) * readerValue G {a,b,x} (ReaderLabel m q) := by
  unfold readerValue
  obtain ⟨A, B, X, hf⟩ := readerFactorization m q
  refine binary_diagonal_le G (I := insert x V) (J := {a,b}) (K := V) (L := {a,b,x})
    (D := Fin m → Fin q) (E := Fin m → Fin q) (F := Fin m → Fin q)
    (H := ReaderLabel m q) ⟨a, ha⟩ ⟨a, by simp⟩ (fun s y z =>
      (if ∀ h : s ∈ V, y.1 (Set.mem_insert_of_mem x h) = z.1 h then (1 : 𝕜) else 0) *
      (readerSpike a s (fun h => (A (z.2 (by rw [h]; simp)) (z.1 (h.symm ▸ ha))
          (y.2 (by rw [h]; simp)) : 𝕜)) *
       readerSpike b s (fun h => (B (z.2 (by rw [h]; simp)) (z.1 (h.symm ▸ hb))
          (y.2 (by rw [h]; simp)) : 𝕜)) *
       readerSpike x s (fun h => (X (z.2 (by rw [h]; simp))
          (y.1 (by rw [h]; simp)) : 𝕜)))) ?_
  intro y
  rw [readerDiagonal_split (𝕜 := 𝕜)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc := congrArg (fun r : ℚ => (r : 𝕜))
    (hf i ((y a).2 (by simp)) ((y b).2 (by simp)) ((y x).1 (by simp)))
  simp only [apply_ite (fun r : ℚ => (r : 𝕜))] at hc
  push_cast at hc
  rw [hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    readerKeep_prod (𝕜 := 𝕜) (fun s => (y s).1) i]
  simp only [readerSpike_prod]

end
end Q484.Perimeter.Scalar


