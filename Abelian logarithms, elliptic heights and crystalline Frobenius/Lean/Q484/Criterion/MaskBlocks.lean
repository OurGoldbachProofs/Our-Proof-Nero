import Q484.Criterion.PrescribedDigits

namespace Q484.Criterion

variable {I J σ : Type*}

/-- Concatenate the main block and the first correction factor. -/
def maskLeft (D : Matrix I I σ) (P : Matrix I J σ) : Matrix I (I ⊕ J) σ :=
  Matrix.of fun i j => Sum.elim (D i) (P i) j

/-- Stack a symbolic identity over the second correction factor. -/
def maskRight [DecidableEq I] (Q : Matrix J I σ) (i₀ i₁ : σ) : Matrix (I ⊕ J) I σ :=
  Matrix.of fun i j => Sum.elim (fun k => if k = j then i₁ else i₀) (fun k => Q k j) i

theorem maskBlocks [Fintype I] [Fintype J] [DecidableEq I]
    (D : Matrix I I σ) (P : Matrix I J σ) (Q : Matrix J I σ)
    (mask : σ → Option Bool) (i₀ i₁ : σ)
    (h₀ : mask i₀ = some false) (h₁ : mask i₁ = some true)
    (f : σ → ℂ) (hf : ∀ i b, mask i = some b → f i = if b then 1 else 0) :
    (maskLeft D P).map f * (maskRight Q i₀ i₁).map f =
      D.map f + P.map f * Q.map f := by
  have hz : f i₀ = 0 := hf i₀ false h₀
  have ho : f i₁ = 1 := hf i₁ true h₁
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.add_apply, Matrix.mul_apply]
  simp [Matrix.map_apply, maskLeft, maskRight, apply_ite f, hz, ho, mul_ite]

end Q484.Criterion
