import Q484.Compression.AtomPhase

namespace Q484.Compression
open scoped Classical

theorem weighted_atom_error {σ τ S κ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype τ] [DecidableEq τ] [Fintype κ]
    (full : Finset σ) (a : ↥full → S → ((τ → ℤ) →+ ℂ))
    (z z' : ↥full → ((τ → ℤ) →+ ℂ))
    (δ : κ → ↥full → τ → ℤ) (proper : κ → σ → ℂ)
    (c : κ → ℂ) (x : κ → ℤ) (t : ↥full → S)
    (B E : ℝ) (hb : 0 ≤ B) (he : 0 ≤ E)
    (hx : ∀ i, ‖(x i : ℂ)‖ ≤ B)
    (hz : ∀ i j, ‖z' j (δ i j) - z j (δ i j)‖ ≤ E) :
    let v := fun u => ∑ i, (x i : ℂ) • atomPhase full a u (δ i) (proper i) (c i)
    (v z' t).1 = (v z t).1 ∧
    ∀ j, ‖(v z' t).2 j - (v z t).2 j‖ ≤ Fintype.card κ * (B * E) := by
  intro v
  constructor
  · simp only [v, Finset.sum_apply, Pi.smul_apply, Prod.fst_sum, Prod.smul_fst, atomPhase]
  intro j
  simp only [v, Finset.sum_apply, Pi.smul_apply, Prod.snd_sum, Prod.smul_snd, atomPhase,
    smul_eq_mul, ← Finset.sum_sub_distrib]
  have hlin (i : κ) :
      ‖atomLinear full z' (δ i) (proper i) j - atomLinear full z (δ i) (proper i) j‖ ≤ E := by
    by_cases h : j ∈ full
    · simpa [atomLinear, h] using hz i ⟨j,h⟩
    · simpa [atomLinear, h] using he
  refine (norm_sum_le _ _).trans ?_
  have haux := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul (hx i) (hlin i) (norm_nonneg _) hb)
  simpa only [← mul_sub, norm_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using haux

end Q484.Compression
