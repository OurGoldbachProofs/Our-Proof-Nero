import Q484.Spectral.SweepChainMoment
import Q484.Spectral.TensorError

namespace Q484.Spectral

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A signed partial permutation may reuse a row in different columns. -/
def signedSweepColumns (Y : Matrix ι κ ℂ) : Prop :=
  ∀ j, ∃ i, (Y i j = 1 ∨ Y i j = -1) ∧ ∀ k, k ≠ i → Y k j = 0

theorem signedSweepColumns.energy {Y : Matrix ι κ ℂ} (h : signedSweepColumns Y) :
    frobeniusSq Y = Fintype.card κ := by
  classical
  unfold frobeniusSq
  have column (j : κ) : ∑ i, ‖Y i j‖ ^ 2 = 1 := by
    obtain ⟨i, hi, hz⟩ := h j
    rw [Finset.sum_eq_single i]
    · rcases hi with hi | hi <;> simp [hi]
    · exact fun k _ hk => by simp [hz k hk]
    · simp
  simp [column]

theorem sweepCheckBound {Y : Matrix ι κ ℂ} (h : signedSweepColumns Y) (ε : ℝ) :
    frobeniusSq Y / (Fintype.card κ : ℝ) ≤ (ε ^ 0 * (1+ε) ^ 0) ^ 2 := by
  rw [h.energy]
  simpa using div_self_le_one (Fintype.card κ : ℝ)

theorem sweepFrobenius_sub (Y E : Matrix ι κ ℂ) :
    Real.sqrt (frobeniusSq (Y-E)) ≤ Real.sqrt (frobeniusSq Y) + Real.sqrt (frobeniusSq E) := by
  have h := arrayNorm_add_le (fun p : κ × ι => Y p.2 p.1) (fun p => -E p.2 p.1)
  simpa [arrayNorm, arraySq, frobeniusSq, Fintype.sum_prod_type, sub_eq_add_neg] using h

variable [Nonempty κ]

/-- The normalized Frobenius error controls the two choices of a cell.
The powers on the right are exactly the counter increments in SweepChain. -/
theorem sweepCellBounds {Y E : Matrix ι κ ℂ} (hy : signedSweepColumns Y)
    {ε : ℝ} (he : Real.sqrt (frobeniusSq E) / Real.sqrt (frobeniusSq Y) = ε) :
    frobeniusSq E / (Fintype.card κ : ℝ) ≤ (ε ^ 1 * (1+ε) ^ 0) ^ 2 ∧
    frobeniusSq (Y-E) / (Fintype.card κ : ℝ) ≤ (ε ^ 0 * (1+ε) ^ 1) ^ 2 := by
  have nn (V : Matrix ι κ ℂ) : 0 ≤ frobeniusSq V := by unfold frobeniusSq; positivity
  rw [hy.energy] at he
  have hp : 0 < Real.sqrt (Fintype.card κ : ℝ) := by positivity
  have eq := (div_eq_iff hp.ne').mp he
  have square := congrArg (fun x : ℝ => x ^ 2) eq
  simp only [mul_pow, Real.sq_sqrt (nn E), Real.sq_sqrt (Nat.cast_nonneg _)] at square
  constructor
  · simp only [pow_one, pow_zero, mul_one]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card κ)).mpr square.le
  · simp only [pow_zero, one_mul, pow_one]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card κ)).mpr
    have tri := sweepFrobenius_sub Y E
    rw [hy.energy, eq, ← one_add_mul] at tri
    have sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) tri 2
    rwa [Real.sq_sqrt (nn _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at sq

end Q484.Spectral
