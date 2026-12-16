import Q484.Smooth.CoordinatePhase

namespace Q484.Smooth

variable {k n : ℕ} [NeZero n] {W κ V Y : Type*} [Fintype κ] [DecidableEq κ]
    [AddCommGroup V] [Module ℂ V] [Fintype Y] [DecidableEq Y]

theorem coordinateAlphabet (v : W → (Fin k → κ) → V)
    (b : W → Fin k → κ → ℂ) (p : Fin k → κ) (T : (W → V) → Matrix Y Y ℂ) :
    selectionAlphabet n Finset.univ (coordinatePhase v b p) T =
      blockAlphabet n (fun s : Finset (Fin k) => fun i =>
        T (fun w => (-1 : ℂ) ^ (k - s.card) •
          ∑ a, (∏ j, ((if a j = p j then ((i j).val : ℂ) else 0) + b w j (a j))) •
            v w a)) := by
  unfold selectionAlphabet signedPhase
  simp only [coordinatePhase_sum, Fintype.card_fin, Int.cast_natCast] <;> rfl

end Q484.Smooth

