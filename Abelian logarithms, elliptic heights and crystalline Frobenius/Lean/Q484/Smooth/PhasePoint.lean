import Q484.Smooth.PhaseAction
import Q484.Smooth.CharacterProduct
import Q484.Compression.PhaseFactor

namespace Q484.Smooth
open Q484.Compression MvPolynomial

variable {σ : Type*} [Fintype σ] [DecidableEq σ] (full : Finset σ) (m J : ℕ)

private theorem properExponent_zero_iff (d : Fin (fullᶜ).card → ℕ) :
    properExponent full d = 0 ↔ d = 0 := by
  constructor
  · intro h
    funext j
    obtain ⟨x, rfl⟩ := (Finset.equivFin fullᶜ).surjective j
    have hh := DFunLike.congr_fun h x.val
    simpa [properExponent, Finset.mem_compl.mp x.property] using hh
  · rintro rfl
    ext x
    simp [properExponent]

private theorem properIdentity (a b : Fin (fullᶜ).card → ℕ) :
    (if b ≤ a then (1 : MvPolynomial σ ℂ).coeff (properExponent full (a - b)) else 0) =
      if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst b
    simp [coeff_one, (properExponent_zero_iff full 0).mpr rfl]
  by_cases k : b ≤ a
  · have hn : a - b ≠ 0 := fun e => h (le_antisymm (tsub_eq_zero_iff_le.mp e) k)
    have hp := mt (properExponent_zero_iff full (a-b)).mp hn
    simp [h,k,coeff_one,hp, Ne.symm hp]
  · simp [h,k]

private theorem fullShift (v : σ → ℂ) (a b : ↥full → Fin m) :
    (if b ≤ a then ∏ x : ↥full, (v x.val)^((a x).val - (b x).val) /
      (((a x).val - (b x).val).factorial : ℂ) else 0) =
      ∏ x : ↥full, characterShift m (v x.val) (a x) (b x) := by
  by_cases h : b ≤ a
  · rw [if_pos h]
    refine Finset.prod_congr rfl fun x _ => ?_
    have hx : (b x).val ≤ (a x).val := h x
    rw [characterShift, Matrix.of_apply, if_pos hx]
  · rw [if_neg h]
    have hn : ¬ ∀ x, (b x).val ≤ (a x).val := fun k => h (fun x => k x)
    obtain ⟨x,hx⟩ := not_forall.mp hn
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ x)
    rw [characterShift, Matrix.of_apply, if_neg hx]

theorem phasePoint (z : ℂ) (v : σ → ℂ) (hv : ∀ i ∉ full, v i = 0)
    (a b : RetainedBox full m J) :
    let A := retainedBoxEquiv full m J a
    let B := retainedBoxEquiv full m J b
    phaseAction full m J (z,v) a b = Complex.exp z *
      (∏ x : ↥full, characterShift m (v x.val) (A.1 x) (B.1 x)) *
      (if A.2 = B.2 then 1 else 0) := by
  intro A B
  let K := J + full.card * (m-1)
  let P := phaseCoupling K expWeight (∑ i ∈ full, C (v i) * X i)
  have hl : phaseLinear v = ∑ i ∈ full, C (v i) * X i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ full)
    intro i _ hi
    simp [hv i hi]
  have hp : ∀ d ∈ P.support, ∀ x ∉ full, d x = 0 :=
    phaseCoupling_linear_support full v K expWeight
  have hq : ∀ d ∈ (1 : MvPolynomial σ ℂ).support, ∀ x ∈ full, d x = 0 := by
    intro d hd x _
    have hz : d = 0 := by simpa using hd
    simp [hz]
  have hh := split_phase_entry full P 1 hp hq m J
    (fun x k => (v x.val)^k / (k.factorial : ℂ)) (phaseWeights_coeff full v K) a b
  rw [mul_one] at hh
  change retainedMatrix full m J (polyMul P) a b =
    (if B.1 ≤ A.1 then ∏ x : ↥full, (v x.val)^((A.1 x).val - (B.1 x).val) /
      (((A.1 x).val - (B.1 x).val).factorial : ℂ) else 0) *
    (if B.2.val ≤ A.2.val then (1 : MvPolynomial σ ℂ).coeff
      (properExponent full (A.2.val - B.2.val)) else 0) at hh
  rw [fullShift, properIdentity] at hh
  simp only [Subtype.val_inj] at hh
  simp only [phaseAction, Matrix.smul_apply, smul_eq_mul, hl]
  change Complex.exp z * retainedMatrix full m J (polyMul P) a b = _
  rw [hh, mul_assoc]

end Q484.Smooth
