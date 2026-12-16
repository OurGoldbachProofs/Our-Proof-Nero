import Mathlib

namespace Q484.Readout
noncomputable section

variable {d : ℕ}

def wordIndex (w : Σ n : ℕ, Fin n → Fin d) (i : Fin d) : ℕ :=
  ∑ j, if w.2 j = i then 1 else 0

theorem wordIndex_prod (w : Σ n : ℕ, Fin n → Fin d) (z : Fin d → ℂ) :
    (∏ i, z i ^ wordIndex w i) = ∏ j, z (w.2 j) := by
  simp only [wordIndex, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  rw [Finset.prod_eq_single (w.2 j)]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

def collectWords (a : (Σ n : ℕ, Fin n → Fin d) → ℂ) (k : Fin d → ℕ) : ℂ :=
  ∑' w : ↥((wordIndex (d := d)) ⁻¹' {k}), a w.val

theorem collectWords_hasSum (a : (Σ n : ℕ, Fin n → Fin d) → ℂ) (z : Fin d → ℂ)
    {x : ℂ} (h : HasSum (fun w : Σ n : ℕ, Fin n → Fin d => a w * ∏ i, z (w.2 i)) x) :
    HasSum (fun k => collectWords a k * ∏ i, z i ^ k i) x := by
  refine (h.tsum_fiberwise wordIndex).congr_fun ?_
  intro k
  rw [collectWords, ← tsum_mul_right]
  apply tsum_congr
  intro w
  have he : wordIndex w.val = k := w.property
  exact congrArg (fun c => a w.val * c)
    ((wordIndex_prod w.val z).symm.trans (congrArg (fun b : Fin d → ℕ =>
      ∏ i, z i ^ b i) he)).symm

end
end Q484.Readout
