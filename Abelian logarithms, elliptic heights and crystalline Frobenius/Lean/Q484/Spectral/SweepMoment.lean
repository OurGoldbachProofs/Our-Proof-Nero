import Q484.Spectral.GramNorm

namespace Q484.Spectral

variable {Ω ι κ : Type*} [Fintype Ω] [Fintype ι] [Fintype κ]

/-- The unnormalized second moment invariant along a sweep. -/
def sweepMoment (W : Ω → Matrix ι κ ℂ) (m : ℝ) : Prop :=
  (∑ ω, frobeniusSq (W ω)) = (Fintype.card Ω : ℝ) * m

theorem sweepMoment.one (κ : Type*) [Fintype κ] [DecidableEq κ] :
    sweepMoment (fun _ : Unit => (1 : Matrix κ κ ℂ)) (Fintype.card κ) := by
  have entry (i j : κ) :
      ‖(1 : Matrix κ κ ℂ) i j‖ ^ 2 = if i = j then (1 : ℝ) else 0 := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  simp [sweepMoment, frobeniusSq, entry]

theorem sweepMoment.mean [Nonempty Ω] {W : Ω → Matrix ι κ ℂ} {m : ℝ}
    (h : sweepMoment W m) :
    (∑ ω, frobeniusSq (W ω)) / (Fintype.card Ω : ℝ) = m := by
  unfold sweepMoment at h
  rw [h, mul_comm, mul_div_cancel_right₀ _ (by positivity)]

variable {α : Type*} {d : α → Type*} [Fintype α] [DecidableEq α]
  [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]

/-- Append the independent choices of a node to the previous sample. -/
noncomputable def sweepAppend (V : Matrix ι (∀ i, d i) ℂ)
    (W : Ω → Matrix (∀ i, d i) κ ℂ)
    (ω : Ω × (∀ i, Equiv.Perm (d i)) × (∀ i, d i → Bool)) : Matrix ι κ ℂ :=
  legSignedColumns (V.submatrix id (legPerm ω.2.1)) ω.2.2 * W ω.1

/-- Appendix B, lines 5175–5182. The old sample can encode any number of
earlier nodes, with an arbitrary dependence of the incoming matrix on it. -/
theorem sweepMoment.step [Nonempty (∀ i, d i)]
    {W : Ω → Matrix (∀ i, d i) κ ℂ} {m : ℝ}
    (h : sweepMoment W m) (V : Matrix ι (∀ i, d i) ℂ) :
    sweepMoment (sweepAppend V W)
      (m * (frobeniusSq V / (Fintype.card (∀ i, d i) : ℝ))) := by
  unfold sweepMoment at *
  have hd : (Fintype.card (∀ i, d i) : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hd
  simp only [Fintype.sum_prod_type, sweepAppend, Fintype.card_prod, Nat.cast_mul]
  rw [Finset.mul_sum]
  simp only [legGramNorm, ← Finset.mul_sum]
  rw [h]
  field_simp

end Q484.Spectral
