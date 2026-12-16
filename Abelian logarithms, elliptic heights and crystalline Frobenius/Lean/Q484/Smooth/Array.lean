import Q484.Smooth.Bits

namespace Q484.Smooth

noncomputable section

variable {N s m H n : ℕ}

def samplePhase (d : Fin H × (Fin m → Fin (N / 2^s)))
    (y : Fin (m*s) → Bool) (j : Fin (m*s)) : ℝ :=
  let a := (finProdFinEquiv (m := m) (n := s)).symm j
  retainedPhase (N := N) ((retainedBitEquiv s).symm (fun b =>
    y (finProdFinEquiv (a.1,b))), d.2 a.1) a.2

theorem sampleIndicator (d : Fin H × (Fin m → Fin (N / 2^s)))
    (y : Fin (m*s) → Bool) (j : Fin (m*s)) :
    halfIndicator (y j) (samplePhase (N := N) d y j) = 1 := by
  let e : Fin m × Fin s ≃ Fin (m*s) := finProdFinEquiv
  let a := e.symm j
  let b := (retainedBitEquiv s).symm (fun k => y (e (a.1,k)))
  have hb : retainedBit b a.2 = y j := by
    have h := congrFun ((retainedBitEquiv s).apply_symm_apply
      (fun k => y (e (a.1,k)))) a.2
    change retainedBit b a.2 = y (e (e.symm j)) at h
    rwa [e.apply_symm_apply] at h
  rw [← hb]
  exact retainedIndicator (N := N) (b, d.2 a.1) a.2

/-- All coordinates and all retained data indices. -/
theorem sampleMass (N s m H : ℕ) (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∑ d : Fin H × (Fin m → Fin (N / 2^s)), ∑ y : Fin (m*s) → Bool,
      ∑ x : Fin (m*s) → Bool, |(∏ j, correctedHalf centeredLength (cosineDensity n)
        δ (x j) (samplePhase (N := N) d y j)) - (if x = y then 1 else 0)|) ≤
      2 ^ (m*s + 1) * (Fintype.card (Fin H × (Fin m → Fin (N / 2^s))) : ℝ) *
      ((m*s : ℕ) : ℝ) * (8 * Real.sqrt n * Real.exp (-(4 * δ ^ 2) * n)) := by
  refine smoothArrayMass (fun d y j b => correctedHalf centeredLength
    (cosineDensity n) δ b (samplePhase (N := N) (m := m) (s := s) (H := H) d y j))
    _ (fun d y j b => (((corrected_cosine_bounds hn hδ _).2 b).1))
    (fun d y j => (corrected_cosine_bounds hn hδ _).1) ?_
  intro d y j
  have h := ((corrected_cosine_bounds hn hδ (samplePhase (N := N) (s := s)
    (m := m) d y j)).2 (y j)).2
  rw [sampleIndicator, abs_sub_comm] at h
  exact (le_abs_self _).trans h

end

end Q484.Smooth
