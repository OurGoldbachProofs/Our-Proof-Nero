import Q484.Compression.AtomPhase
import Q484.Compression.ReadoutCharacter
import Q484.Readout.LabelGrid

namespace Q484.Compression
open Q484.Readout
open scoped Classical

theorem weighted_atom_size {σ Λ κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ]
    {n N : ℕ} [NeZero N] (full : Finset σ)
    (v : ↥full → Λ → Fin n → ZMod N) (H : ↥full → Fin n → ℂ)
    (δ : κ → ↥full → Fin n → ℤ) (proper : κ → σ → ℂ)
    (c : κ → ℂ) (x : κ → ℤ) (t : ↥full → Λ)
    (B L : ℝ) (hb : 0 ≤ B) (hc : ∀ i, (c i).re = 0)
    (hx : ∀ i, ‖(x i : ℂ)‖ ≤ B)
    (hz : ∀ i j, ‖gridLabelB full H j (δ i j)‖ ≤ L)
    (hp : ∀ i j, j ∈ fullᶜ → ‖proper i j‖ ≤ L) :
    let z := (∑ i, (x i : ℂ) • atomPhase full (gridLabelA full v)
      (gridLabelB full H) (δ i) (proper i) (c i)) t
    ‖Complex.exp z.1‖ = 1 ∧ ∀ j, ‖z.2 j‖ ≤ (Fintype.card κ : ℝ) * (B * L) := by
  intro z
  constructor
  · simp only [z, Finset.sum_apply, Pi.smul_apply, Prod.fst_sum, Prod.smul_fst,
      smul_eq_mul, atomPhase, Complex.exp_sum, Complex.exp_int_mul,
      Complex.exp_add, gridLabelA, readout_character, norm_prod, norm_zpow, norm_mul,
      AddChar.norm_apply, Complex.norm_exp, hc, Real.exp_zero, Finset.prod_const_one, one_mul,
      one_zpow]
  intro j
  simp only [z, Finset.sum_apply, Pi.smul_apply, Prod.snd_sum, Prod.smul_snd, smul_eq_mul,
    atomPhase]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : κ, B * L := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul]
      refine mul_le_mul (hx i) ?_ (norm_nonneg _) hb
      by_cases hj : j ∈ full
      · simpa [atomLinear, hj] using hz i ⟨j,hj⟩
      · simpa [atomLinear, hj] using hp i j (Finset.mem_compl.mpr hj)
    _ = _ := by simp

end Q484.Compression
