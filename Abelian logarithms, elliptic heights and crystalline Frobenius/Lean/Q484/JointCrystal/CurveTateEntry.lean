import Mathlib
namespace Q484.JointCrystal
open Polynomial

theorem tateEntry {p : ℕ} [Fact p.Prime]
    (x : ∀ n : ℕ, ZMod (p^n))
    (hx : ∀ m n (h : m ≤ n), ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m)) (x n) = x m) :
    ∃ a : ℤ_[p], ∀ n, PadicInt.toZModPow n a = x n := by
  let f : ∀ n : ℕ, ℤ[X] →+* ZMod (p^n) := fun n =>
    eval₂RingHom (Int.castRingHom _) (x n)
  have hf : ∀ m n (h : m ≤ n), (ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m))).comp
      (f n) = f m := by
    intro m n h
    ext
    · simp [f]
    · simpa [f] using hx m n h
  refine ⟨PadicInt.lift hf X,?_⟩
  intro n
  have he := DFunLike.congr_fun (PadicInt.lift_spec hf n) X
  simpa [f] using he

theorem tateOne {p : ℕ} [Fact p.Prime] (a : ℤ_[p]) :
    ZMod.castHom (show p ∣ p^1 by simp) (ZMod p) (PadicInt.toZModPow 1 a) =
      PadicInt.toZMod a := by
  have h : a - (a.appr 1 : ℤ_[p]) ∈ RingHom.ker PadicInt.toZMod := by
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
    simpa only [pow_one] using PadicInt.appr_spec 1 a
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, map_natCast] at h
  change ZMod.castHom _ (ZMod p) ((a.appr 1 : ℕ) : ZMod (p^1)) = _
  rw [map_natCast, h]

end Q484.JointCrystal
