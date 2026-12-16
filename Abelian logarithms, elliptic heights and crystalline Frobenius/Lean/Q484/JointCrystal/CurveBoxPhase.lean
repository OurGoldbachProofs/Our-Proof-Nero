import Q484.JointCrystal.CurveBoxDual
import Q484.JointCrystal.CurveBoxCharacter
import Q484.FourierCut.GridSymbol
import Q484.FourierCut.FamilyMap
import Q484.Smooth.GlobalShiftFourier

namespace Q484.JointCrystal
open Q484.FourierCut Q484.Smooth Q484.Readout
set_option maxHeartbeats 1200000
variable {K : Type} [Field K] {d N : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)

private theorem curvePhaseReduce (n : ℤ) (v : ZMod N) (h : (n : ZMod N) = v) :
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

theorem curvePhaseGrid (x : Fin d → ZMod N) (u : Fin d → ℤ) :
    realPhase (Q484.FourierCut.gridPoint (torsionEquiv d N x)) u =
      ZMod.stdAddChar (∑ i, (u i : ZMod N) * x i) := by
  rw [realPhase_gridPoint, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  have hx := curvePhaseReduce (N := N) (∑ i, u i * ((x i).val : ℤ))
    (∑ i, (u i : ZMod N) * x i) (by
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val])
  push_cast at hx
  refine hx.trans ?_
  congr 1

theorem curveBoxPhase (M : Matrix (Fin d) (Fin d) (ZMod N)) (hM : IsUnit M)
    (κ : (ZMod N)ˣ) (τ : K →+* ℂ) (ζ : K) (hζ : τ ζ = ZMod.stdAddChar κ.val)
    (χ₀ : G → G →* Kˣ)
    (hformula : ∀ x y : G, (χ₀ x y : K) = ζ ^ (∑ i, x.toAdd i * y.toAdd i).val)
    (u : Fin d → ℤ) (g : G) :
    τ (globalShiftChar χ₀ (curveBoxDual M hM κ) (curveBoxDual_bijective M hM κ)
      (fun i => (u i : ZMod N)) g : K) =
      realPhase (Q484.FourierCut.gridPoint (torsionEquiv d N (curveBoxTransport M hM g.toAdd))) u := by
  let e := Equiv.ofBijective (curveBoxDual M hM κ) (curveBoxDual_bijective M hM κ)
  let y := e.symm (fun i => (u i : ZMod N))
  have hy : dualShift (curveBoxTransport M hM) κ y.toAdd = fun i => (u i : ZMod N) :=
    e.apply_symm_apply _
  have he := dualShift_pair (curveBoxTransport M hM) κ y.toAdd g.toAdd
  rw [hy] at he
  change τ (χ₀ y g : K) = _
  rw [hformula, map_pow, hζ, curvePhaseGrid, he]
  have hp (n : ℕ) : (ZMod.stdAddChar κ.val) ^ n = ZMod.stdAddChar (κ.val * (n : ZMod N)) := by
    induction n with
    | zero => simp [AddChar.map_zero_eq_one]
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, AddChar.map_add_eq_mul, ih.symm, pow_succ]
  rw [hp, ZMod.natCast_zmod_val]

end Q484.JointCrystal
