import Mathlib

noncomputable section
namespace Q484.Signed
open Polynomial

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

def sigmaVeloA (t : ι → K) (e : ι → ℕ) (c : K) (u w : ι → K) : K[X] :=
  (X + C c) * (∏ i, (X - C (t i)) ^ e i) +
    ∑ i, (C (u i) * (X - C (t i)) ^ (e i - 1) + C (w i)) *
      ∏ j ∈ Finset.univ.erase i, (X - C (t j)) ^ e j

def sigmaVeloB (t : ι → K) (e : ι → ℕ) (l : K) : K[X] :=
  C (l ^ 2) * ∏ i, (X - C (t i)) ^ e i

theorem sigma_velo_at_pole (t : ι → K) (e : ι → ℕ) (c : K) (u w : ι → K)
    (ht : Function.Injective t)
    (he : ∀ i, (e i = 1 ∧ u i ≠ 0 ∧ w i = 0) ∨ (e i = 2 ∧ w i ≠ 0))
    (i : ι) : (sigmaVeloA t e c u w).eval (t i) ≠ 0 := by
  have hz : (t i - t i) ^ e i = 0 := by
    rcases he i with h | h <;> simp [h.1]
  change evalRingHom (t i) (sigmaVeloA t e c u w) ≠ 0
  have hX : evalRingHom (t i) X = t i := by change eval (t i) X = _; rw [eval_X]
  have hC (a : K) : evalRingHom (t i) (C a) = a := by change eval (t i) (C a) = _; rw [eval_C]
  simp only [sigmaVeloA, map_add, map_mul, map_prod, map_sum, map_pow, map_sub, hX, hC]
  have hprod (s : Finset ι) (hi : i ∈ s) :
      (∏ j ∈ s, (t i - t j) ^ e j) = 0 := Finset.prod_eq_zero hi hz
  rw [hprod _ (Finset.mem_univ i), mul_zero, zero_add, Finset.sum_eq_single i]
  · apply mul_ne_zero
    · rcases he i with ⟨h, hu, hw⟩ | ⟨h, hw⟩
      · simp [h, hw, hu]
      · simp [h, hw]
    · exact Finset.prod_ne_zero_iff.mpr fun j hj =>
        pow_ne_zero _ (sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (ht h.symm)))
  · intro j _ hji
    rw [hprod _ (Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ i⟩), mul_zero]
  · simp

private theorem sigma_velo_linear (A : K[X]) (a : K) (h : A.eval a ≠ 0) :
    IsCoprime A (X - C a) := by
  have hd : X - C a ∣ A - C (A.eval a) := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, sub_self]
  obtain ⟨q, hq⟩ := hd
  refine ⟨C ((A.eval a)⁻¹), -C ((A.eval a)⁻¹) * q, ?_⟩
  calc
    _ = C ((A.eval a)⁻¹) * (A - (X - C a) * q) := by ring
    _ = 1 := by rw [← hq, sub_sub_cancel, ← C_mul, inv_mul_cancel₀ h, map_one]

theorem sigma_velo_coprime (t : ι → K) (e : ι → ℕ) (c : K) (u w : ι → K) (l : K)
    (ht : Function.Injective t)
    (he : ∀ i, (e i = 1 ∧ u i ≠ 0 ∧ w i = 0) ∨ (e i = 2 ∧ w i ≠ 0))
    (hl : l ≠ 0) : IsCoprime (sigmaVeloA t e c u w) (sigmaVeloB t e l) := by
  have hprod (s : Finset ι) :
      IsCoprime (sigmaVeloA t e c u w) (∏ i ∈ s, (X - C (t i)) ^ e i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, 1, by simp⟩
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact ((sigma_velo_linear _ _ (sigma_velo_at_pole t e c u w ht he i)).pow_right).mul_right ih
  unfold sigmaVeloB
  apply IsCoprime.mul_right _ (hprod Finset.univ)
  exact ⟨0, C ((l ^ 2)⁻¹), by
    rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ (pow_ne_zero _ hl), map_one]⟩

end Q484.Signed



