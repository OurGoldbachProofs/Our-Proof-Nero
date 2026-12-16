import Q484.PositiveSection.ZeroDiscBad
import Q484.Arch.ShiftedJet

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ChartPhysical
open Q484.Local Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.Smooth
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {K L σ : Type} [Field K] [Field L] {d : ℕ}

theorem poleConstant (q : MvPolynomial σ L) :
    letterCoeff q 0 (0 : Fin d → ℕ) = q.coeff 0 := by
  unfold letterCoeff
  rw [Finset.sum_eq_single 0]
  · simp [letterProduct]
  · intro m _ hm
    refine mul_eq_zero.mpr (Or.inr ?_)
    cases hs : m.support.toList with
    | nil =>
      exfalso
      apply hm
      ext j
      exact not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr (fun hj => by
        have ht := Finset.mem_toList.mpr hj
        rw [hs] at ht
        simp at ht))
    | cons j tail =>
      have hj : j ∈ m.support := Finset.mem_toList.mp (by rw [hs]; simp)
      obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      rw [letterProduct, hu, letterPower]
      simp [jetConvolution]
  · intro h
    rw [not_ne_iff.mp (mt MvPolynomial.mem_support_iff.mpr h), zero_mul]

variable [Algebra K L] {A : AbelianVariety K} {E : VectorExtension A}
    {ρ Y : Type} [Fintype ρ] [DecidableEq Y] {n N : ℕ} [NeZero N]
    {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (i : Fin d) (e : Option (Fin n) → Fin n ↪ Fin d)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) L)
    (S : Finset (Fin d → ℕ)) (idx : Y ≃ FullGrid (Fin n) N × ↥S)
    (y x : Y) (hx : ¬chartKeep C Q label (idx x).1)

include hx in
theorem poleColumn :
    shiftedJet S idx 1 (fun u => letterCoeff q (letterCoordinates C Q label i e Δ u)) y x =
      if y = x then q.coeff 0 else 0 := by
  simp only [shiftedJet, Matrix.of_apply, Equiv.Perm.one_apply, letterCoordinates, dif_neg hx]
  by_cases h : y = x
  · subst y
    simp [poleConstant]
  rw [if_neg h]
  split
  · rename_i he
    apply Q484.PositiveSection.zeroLetterCoeffBad
    intro hz
    apply h
    apply idx.injective
    exact Prod.ext he.1 (Subtype.ext (le_antisymm (tsub_eq_zero_iff_le.mp hz) he.2))
  · rfl

include hx in
theorem poleColumnOne :
    shiftedJet S idx 1 (fun u => letterCoeff q (letterCoordinates C Q label i e Δ u)) y x =
      q.coeff 0 * (1 : Matrix Y Y L) y x := by
  rw [poleColumn C Q label i e Δ q S idx y x hx, Matrix.one_apply]
  split <;> simp

end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.poleColumnOne

