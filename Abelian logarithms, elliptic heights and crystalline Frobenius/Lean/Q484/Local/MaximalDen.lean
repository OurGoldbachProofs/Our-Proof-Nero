import Q484.Smooth.IdealNorm

namespace Q484.Local
open Q484.Smooth NumberField
variable {F X : Type*} [Field F] [NumberField F]

def maximalDen (u : X → F) : Ideal (𝓞 F) where
  carrier := {a | ∀ x, ∃ b : 𝓞 F, algebraMap (𝓞 F) F a * u x = algebraMap (𝓞 F) F b}
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' := by
    intro a b ha hb x
    obtain ⟨c, hc⟩ := ha x
    obtain ⟨d, hd⟩ := hb x
    exact ⟨c + d, by rw [map_add, add_mul, hc, hd, map_add]⟩
  smul_mem' := by
    intro a b hb x
    obtain ⟨c, hc⟩ := hb x
    exact ⟨a * c, by rw [smul_eq_mul, map_mul, mul_assoc, hc, map_mul]⟩

theorem maximalDen_clears (u : X → F) (x : X) : IdealClears (maximalDen u) (u x) :=
  fun _ ha => ha x

theorem le_maximalDen {u : X → F} {D : Ideal (𝓞 F)} (h : ∀ x, IdealClears D (u x)) :
    D ≤ maximalDen u :=
  fun a ha x => h x a ha

theorem maximalDen_ne_bot {u : X → F} {D : Ideal (𝓞 F)}
    (hd : D ≠ ⊥) (h : ∀ x, IdealClears D (u x)) : maximalDen u ≠ ⊥ :=
  fun he => hd (le_bot_iff.mp ((le_maximalDen h).trans he.le))

theorem normalizedLogNorm_antitone {D E : Ideal (𝓞 F)} (hd : D ≠ ⊥) (h : D ≤ E) :
    normalizedLogNorm E ≤ normalizedLogNorm D := by
  have he : E ≠ ⊥ := fun he => hd (le_bot_iff.mp (h.trans he.le))
  have hn : Ideal.absNorm E ≤ Ideal.absNorm D :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hd))
      (map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr h))
  exact div_le_div_of_nonneg_right (Real.log_le_log
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr he)))
    (Nat.cast_le.mpr hn)) (Nat.cast_nonneg _)

theorem maximalDen_logNorm_le {u : X → F} {D : Ideal (𝓞 F)}
    (hd : D ≠ ⊥) (h : ∀ x, IdealClears D (u x)) :
    normalizedLogNorm (maximalDen u) ≤ normalizedLogNorm D :=
  normalizedLogNorm_antitone hd (le_maximalDen h)

end Q484.Local

