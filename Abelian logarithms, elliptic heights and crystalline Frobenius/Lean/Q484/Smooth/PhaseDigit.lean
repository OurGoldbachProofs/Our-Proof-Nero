import Q484.Smooth.WordPhase
import Q484.Smooth.DigitWord

namespace Q484.Smooth

open Q484.Tensor

/-- A single coordinate of the selected tensor, with arbitrary starting
    frequencies. The two entries record the values before and after shift. -/
noncomputable def digitPhase {k : ℕ} (a : ℂ) (b : Fin k → ℂ) (v : Fin k → ℤ) : ℂ :=
  wordPhase k (fun t => a * chainMonomial
    (List.ofFn (fun i => (b i, b i + (v i : ℂ)))) t)

theorem digitPhase_eq {k : ℕ} (a : ℂ) (b : Fin k → ℂ) (v : Fin k → ℤ) :
    digitPhase a b v = Complex.exp (a * ∏ i, (v i : ℂ)) := by
  have h := wordPhase_shift (Finset.univ : Finset Unit) (fun _ => True) k
    (fun _ => a) (fun _ => List.ofFn (fun i => (b i, (v i : ℂ))))
    (fun _ _ => List.length_ofFn) (fun _ _ hn => (hn trivial).elim)
  simpa [digitPhase, List.map_ofFn, Function.comp_def, List.prod_ofFn] using h

/-- Line 516. The k subset words implement the signed coordinate
    multiplier. Their starting frequencies can vary independently. -/
theorem phaseDigit {m k : ℕ} (hm : 0 < m) (u : ℤ) (hu : u.natAbs < m ^ k)
    (a : ℂ) (b : Fin k → Fin k → ℂ) :
    ∃ d : Fin k → ℤ, (∀ j, (d j).natAbs < m) ∧
      (∀ j i, (digitFactor m (d j) j i).natAbs ≤ m) ∧
      (∏ j, digitPhase a (b j) (digitFactor m (d j) j)) = Complex.exp ((u : ℂ) * a) := by
  obtain ⟨d, hd, hb, he⟩ := digitWord hm u hu
  refine ⟨d, hd, hb, ?_⟩
  simp only [digitPhase_eq, ← Complex.exp_sum, ← Finset.mul_sum]
  rw [he, mul_comm _ a]
  simp only [Int.cast_sum, Int.cast_prod]

end Q484.Smooth
