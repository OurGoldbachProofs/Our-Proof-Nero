import Q484.Smooth.Mass
import Q484.Smooth.Normalize
import Q484.Smooth.Read

namespace Q484.Smooth

noncomputable section

variable {N s n : ℕ}

def retainedBit (a : Fin (2^s)) (j : Fin s) : Bool :=
  if (a.val / 2^(s-(j.val+1))) % 2 = 0 then false else true

def retainedPhase (x : Fin (2^s) × Fin (N / 2^s)) (j : Fin s) : ℝ :=
  (2 : ℝ)^j.val * ((dyadicEmbedding N s x).val / (N : ℝ))

theorem retainedIndicator (x : Fin (2^s) × Fin (N / 2^s)) (j : Fin s) :
    halfIndicator (retainedBit x.1 j) (retainedPhase x j) = 1 := by
  unfold retainedPhase
  rw [dyadicHalfRead x j.isLt]
  unfold retainedBit
  split <;> simp_all

/-- The retained column at an actual dyadic grid point. This includes
points on the boundaries of the dyadic intervals. -/
theorem retainedMass (x : Fin (2^s) × Fin (N / 2^s)) (hn : 1 ≤ n)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (∑ w : Fin s → Bool, |(∏ j, correctedHalf centeredLength (cosineDensity n) δ
      (w j) (retainedPhase x j)) - (if w = retainedBit x.1 then 1 else 0)|) ≤
      2 * s * (8 * Real.sqrt n * Real.exp (-(4 * δ ^ 2) * n)) := by
  have h := fun j : Fin s => corrected_cosine_bounds hn hδ (retainedPhase x j)
  refine smoothWordMass (fun j b =>
    correctedHalf centeredLength (cosineDensity n) δ b (retainedPhase x j))
    (retainedBit x.1) _ (fun j b => ((h j).2 b).1) (fun j => (h j).1) ?_
  intro j
  have hj := ((h j).2 (retainedBit x.1 j)).2
  rw [retainedIndicator, abs_sub_comm] at hj
  exact (le_abs_self _).trans hj

end

end Q484.Smooth
