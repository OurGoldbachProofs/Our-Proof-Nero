import Q484.FourierCut.GridSymbol
import Q484.Stopping.TargetSample
import Q484.Readout.ShiftFixed

namespace Q484.FourierCut
open Q484.Readout Q484.Main Q484.Smooth Q484.Stopping
open scoped Fin.CommRing
noncomputable section

def flattenShift (n : ℕ) : Fin (Fintype.card (Fin 1 × Letter (Fin n))) ≃
    Unit ⊕ (Option (Fin n) × Fin n) :=
  (Fintype.equivFin (Fin 1 × Letter (Fin n))).symm.trans
    ((Equiv.uniqueProd (Letter (Fin n)) (Fin 1)).trans targetBlock.symm)

variable {n N : ℕ} [NeZero N]

theorem flattenShift_row (x : FullGrid (Fin n) N)
    (j : Fin (Fintype.card (Fin 1 × Letter (Fin n)))) :
    (((flattenOne n N x j).val : ZMod N)) = shiftRow (flattenShift n) x j := by
  obtain ⟨⟨r,l⟩,rfl⟩ := (Fintype.equivFin (Fin 1 × Letter (Fin n))).surjective j
  rw [flattenOne_apply, fullGridFlatten_index, shiftRow, show flattenShift n
    (Fintype.equivFin (Fin 1 × Letter (Fin n)) (r,l)) = targetBlock.symm l by
      simp only [flattenShift, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl]
  rcases l with _ | i | ⟨i,k⟩
  · rfl
  · exact ZMod.natCast_zmod_val _
  · exact ZMod.natCast_zmod_val _
private theorem exp_reduce (n : ℤ) (v : ZMod N) (h : (n : ZMod N) = v) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / N) =
    Complex.exp (2 * Real.pi * Complex.I * v.val / N) := by
  have hz : ((n - (v.val : ℤ) : ℤ) : ZMod N) = 0 := by
    rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, h, sub_self]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hz
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [sub_eq_iff_eq_add.mp hk, ← mul_one (Complex.exp (_ * (v.val : ℂ) / N)),
    ← Complex.exp_int_mul_two_pi_mul_I k, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

set_option maxHeartbeats 900000 in
theorem realPhase_shift (x : FullGrid (Fin n) N)
    (b : Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℤ) :
    realPhase (gridPoint (flattenOne n N x)) b =
      Complex.exp (2 * Real.pi * Complex.I *
        (gridCharacterResidue (shiftMark (shiftBaseMark (flattenShift n)) b)
          (shiftFreq (shiftBaseFreq (flattenShift n)) b) x).val / N) := by
  rw [realPhase_gridPoint]
  have hx := exp_reduce (N := N)
    (∑ j, b j * ((flattenOne n N x j).val : ℤ))
    (gridCharacterResidue (shiftMark (shiftBaseMark (flattenShift n)) b)
      (shiftFreq (shiftBaseFreq (flattenShift n)) b) x) (by
        rw [gridCharacterResidue_sum (flattenShift n) (fun j => (b j : ZMod N)) _ _
          (by simp only [shiftMark_base]) (by intro j i; simp only [shiftFreq_base])]
        simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, flattenShift_row])
  push_cast at hx
  exact hx

variable {G E L : Type} [Group G] [AddCommGroup E]
    [DistribMulAction G E] [Field L]
    (label : (Fin n → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ g : G, g • (N • Q) = N • Q)


theorem shiftFixed_flatten (τ₀ : L →+* ℂ) (ζ : L) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N)) :
    let X := Multiplicative (FullGrid (Fin n) N)
    ∃ χ : X → X →* Lˣ, Function.Injective χ ∧ (∀ a b, χ (a*b) = χ a * χ b) ∧
      ∀ (τ : L →+* ℂ) (g : G) (κ : (ZMod N)ˣ),
        τ ζ = Complex.exp (2 * Real.pi * Complex.I / N) ^ κ.val.val →
        let q := dualGrid label hi ho Q hf g (flattenShift n) κ
        ∀ (hq : Function.Bijective q) (b : Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℤ) (x : X),
          τ (globalShiftChar χ q hq (fun j => (b j : ZMod N)) x : L) =
            realPhase (gridPoint (flattenOne n N
              (fullGridPerm label hi ho Q hf g x.toAdd))) b := by
  intro X
  obtain ⟨χ,hiχ,hm,hc⟩ := shiftFixed label hi ho Q hf (flattenShift n) τ₀ ζ hζ h₀
  refine ⟨χ,hiχ,hm,?_⟩
  intro τ g κ hτ q hq b x
  rw [realPhase_shift]
  exact hc τ g κ hτ hq b x

end
end Q484.FourierCut
