import Q484.Upper.RegisterFaithfulJet

namespace Q484.ChartPhysical
open Q484.FourierCut Q484.Criterion Q484.Tensor Q484.Scales Q484.MovingCompare
open Q484.Upper Q484.Smooth Q484.Stopping Q484.Main Q484.Corners Q484.Compression Q484.Readout Q484.Arch
open Q484.PositiveSection
open scoped Classical Fin.CommRing

theorem pairUnique {K : Type} [Field K] {n N : ℕ} [NeZero N] (τ : K →+* ℂ)
    {χ χ' : Multiplicative (FullGrid (Fin n) N) → Multiplicative (FullGrid (Fin n) N) →* Kˣ}
    (hpair : ∀ (hq : Function.Bijective (fun x => (shiftQ (flattenShift n) N x).toAdd))
        (u : Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℤ) (y : Multiplicative (FullGrid (Fin n) N)),
      τ (globalShiftChar χ (fun x => (shiftQ (flattenShift n) N x).toAdd) hq
        (fun j => (u j : ZMod N)) y : K) = Complex.exp (2 * Real.pi * Complex.I *
          (gridCharacterResidue (shiftMark (shiftBaseMark (flattenShift n)) u)
            (shiftFreq (shiftBaseFreq (flattenShift n)) u) y.toAdd).val / N))
    (hpair' : ∀ (hq : Function.Bijective (fun x => (shiftQ (flattenShift n) N x).toAdd))
        (u : Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℤ) (y : Multiplicative (FullGrid (Fin n) N)),
      τ (globalShiftChar χ' (fun x => (shiftQ (flattenShift n) N x).toAdd) hq
        (fun j => (u j : ZMod N)) y : K) = Complex.exp (2 * Real.pi * Complex.I *
          (gridCharacterResidue (shiftMark (shiftBaseMark (flattenShift n)) u)
            (shiftFreq (shiftBaseFreq (flattenShift n)) u) y.toAdd).val / N)) :
    χ = χ' := by
  funext x
  apply MonoidHom.ext
  intro y
  apply Units.ext
  apply τ.injective
  let q := fun z => (shiftQ (flattenShift n) N z).toAdd
  have hq : Function.Bijective q := (shiftQ (flattenShift n) N).bijective
  let u := fun j => ((q x j).val : ℤ)
  have hu : (fun j => (u j : ZMod N)) = q x := by
    funext j
    simp only [u, Int.cast_natCast, ZMod.natCast_zmod_val]
  have he : (Equiv.ofBijective q hq).symm (q x) = x :=
    (Equiv.ofBijective q hq).symm_apply_apply x
  have h := (hpair hq u y).trans (hpair' hq u y).symm
  change τ (globalShiftChar χ q hq (fun j => (u j : ZMod N)) y : K) =
    τ (globalShiftChar χ' q hq (fun j => (u j : ZMod N)) y : K) at h
  unfold globalShiftChar at h
  rw [hu, he] at h
  exact h

end Q484.ChartPhysical
