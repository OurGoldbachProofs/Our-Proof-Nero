import Q484.Smooth.SlotTransform
import Q484.Smooth.SimplexNodes

namespace Q484.Smooth
open Q484.Corners
noncomputable section

variable {K : Type*} [Field K] {N : ℕ} [NeZero N]

theorem residue_phase (τ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (u : ℂ) (hu : τ ζ = Complex.exp u) (a : ZMod N) (b : ℤ) (hab : (b : ZMod N) = a) :
    τ (ζ ^ a.val) = Complex.exp (b * u) := by
  have hz : (((b - (a.val : ℤ) : ℤ) : ZMod N)) = 0 := by
    rw [Int.cast_sub, hab, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hz
  have hζ₀ : τ ζ ≠ 0 := by rw [hu]; exact Complex.exp_ne_zero _
  rw [Complex.exp_int_mul, ← hu, map_pow, sub_eq_iff_eq_add.mp hk,
    zpow_add₀ hζ₀, zpow_mul, zpow_natCast, ← map_pow τ ζ N, hζ, map_one, one_zpow,
    one_mul, zpow_natCast]

variable {R G σ : Type} {k d J : ℕ}
    (slot : Fin k ↪ R) (q : R → G → Fin d → ZMod N)

def slotResidue (weight : (Fin k → Fin d) → ℤ) (g : R → G) : ZMod N :=
  ∑ a : Fin k → Fin d, (∏ t, q (slot t) (g (slot t)) (a t)) * (weight a : ZMod N)

def slotLift (f : R → JetIndex d J × G) (t : Fin k) (b : Fin d) : ℤ :=
  ((q (slot t) (f (slot t)).2 b).val : ℤ) + N * ((f (slot t)).1.val b : ℤ)

theorem slotLift_cast (f : R → JetIndex d J × G) (t : Fin k) (b : Fin d) :
    (slotLift slot q f t b : ZMod N) = q (slot t) (f (slot t)).2 b := by
  simp [slotLift]

theorem slotLift_node (M : R → Matrix (Fin d) (Fin d) ℂ)
    (f : R → JetIndex d J × G) (t : Fin k) (b : Fin d) :
    simplexNode (M (slot t)) (q (slot t) (f (slot t)).2) (f (slot t)).1 b =
      ∑ a, M (slot t) b a * (slotLift slot q f t a : ℂ) := by
  simp [simplexNode, Matrix.mulVec, dotProduct, slotLift]

theorem slotResidue_phase (τ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (u : ℂ) (hu : τ ζ = Complex.exp u) (weight : (Fin k → Fin d) → ℤ)
    (f : R → JetIndex d J × G) :
    τ (ζ ^ (slotResidue slot q weight (fun r => (f r).2)).val) =
      Complex.exp ((∑ a : Fin k → Fin d, (∏ t, (slotLift slot q f t (a t) : ℂ)) * (weight a : ℂ)) * u) := by
  have he : ((∑ a : Fin k → Fin d, (∏ t, slotLift slot q f t (a t)) * weight a : ℤ) : ZMod N) =
      slotResidue slot q weight (fun r => (f r).2) := by
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_prod, slotLift_cast, slotResidue]
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_prod] using
    residue_phase τ ζ hζ u hu _ _ he

end
end Q484.Smooth


