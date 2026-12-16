import Q484.Smooth.GlobalShiftFourier

namespace Q484.Readout
open Q484.Smooth

theorem shiftCharacter {G L : Type*} [AddGroup G] [Field L] {N d : ℕ} [NeZero N]
    (τ : L →+* ℂ) (ζ : L) (hζ : ζ ^ N = 1)
    (hτ : τ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    (q : Multiplicative G ≃* Multiplicative (Fin d → ZMod N))
    (H : (Fin d → ZMod N) → G → ZMod N)
    (h₁ : ∀ u v y, H (u+v) y = H u y + H v y)
    (h₂ : ∀ u y z, H u (y+z) = H u y + H u z) :
    ∃ χ : Multiplicative G → Multiplicative G →* Lˣ,
      (∀ a b, χ (a*b) = χ a * χ b) ∧
      ∀ (hq : Function.Bijective (fun x => (q x).toAdd)) u (y : Multiplicative G),
        τ (globalShiftChar χ (fun x => (q x).toAdd) hq u y : L) =
          Complex.exp (2 * Real.pi * Complex.I * ((H u y.toAdd).val : ℂ) / N) := by
  have hz : ζ ≠ 0 := by
    intro h
    rw [h, map_zero] at hτ
    exact Complex.exp_ne_zero _ hτ.symm
  let φ : ZMod N → Lˣ := fun a => Units.mk0 (ζ ^ a.val) (pow_ne_zero _ hz)
  have ha (a b : ZMod N) : φ (a + b) = φ a * φ b := by
    apply Units.ext
    change ζ ^ (a+b).val = ζ ^ a.val * ζ ^ b.val
    have hv : (a+b).val = (a.val + b.val) % N := by
      simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using ZMod.val_natCast N (a.val + b.val)
    rw [hv, ← pow_add]
    conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) N, pow_add, pow_mul, hζ, one_pow, mul_one]
  let χ : Multiplicative G → Multiplicative G →* Lˣ := fun x =>
    { toFun := fun y => φ (H (q x).toAdd y.toAdd)
      map_one' := by
        have h : H (q x).toAdd 0 = 0 := by
          have h := h₂ (q x).toAdd 0 0
          rw [zero_add] at h
          exact add_left_cancel (show H (q x).toAdd 0 + H (q x).toAdd 0 =
            H (q x).toAdd 0 + 0 by rw [← h, add_zero])
        change φ (H (q x).toAdd 0) = 1
        rw [h]
        apply Units.ext
        change ζ ^ (0 : ZMod N).val = 1
        simp
      map_mul' := by
        intro a b
        change φ (H (q x).toAdd (a.toAdd + b.toAdd)) = _
        rw [h₂, ha] }
  refine ⟨χ, ?_, ?_⟩
  · intro a b
    apply MonoidHom.ext
    intro y
    change φ (H (q (a*b)).toAdd y.toAdd) =
      φ (H (q a).toAdd y.toAdd) * φ (H (q b).toAdd y.toAdd)
    rw [map_mul]
    exact (congrArg φ (h₁ (q a).toAdd (q b).toAdd y.toAdd)).trans (ha _ _)
  · intro hq u y
    let e := Equiv.ofBijective (fun x => (q x).toAdd) hq
    have hu : (q (e.symm u)).toAdd = u := e.apply_symm_apply u
    change τ (ζ ^ (H (q (e.symm u)).toAdd y.toAdd).val) = _
    rw [hu, map_pow, hτ, ← Complex.exp_nat_mul]
    congr 1
    ring

end Q484.Readout
