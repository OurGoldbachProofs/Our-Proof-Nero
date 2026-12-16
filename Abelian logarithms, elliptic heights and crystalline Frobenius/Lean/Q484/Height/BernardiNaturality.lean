import Q484.Height.BernardiBaseChange

namespace Q484.Height
open PowerSeries
variable {K L : Type*} [CommRing K] [CommRing L]

noncomputable def reciprocalLeft (σ : PowerSeries K) (u v : K) :=
  bernardiTaylor σ 0 * C (rescale (u+v) σ) * bernardiTaylor σ (v-u)

noncomputable def reciprocalRight (σ : PowerSeries K) (u v : K) :=
  bernardiTaylor σ v * C (rescale u (derivative σ)) * bernardiTaylor σ (-u) * C (rescale v σ) +
  bernardiTaylor σ v * C (rescale u σ) * derivative (bernardiTaylor σ (-u)) * C (rescale v σ) +
  bernardiTaylor σ v * C (rescale u σ) * bernardiTaylor σ (-u) * C (rescale v (derivative σ)) -
  derivative (bernardiTaylor σ v) * C (rescale u σ) * bernardiTaylor σ (-u) * C (rescale v σ)

variable (f : K →+* L) (σ : PowerSeries K) (u v : K)

theorem reciprocalLeft_map :
    PowerSeries.map (PowerSeries.map f) (reciprocalLeft σ u v) =
      reciprocalLeft (PowerSeries.map f σ) (f u) (f v) := by
  simp only [reciprocalLeft, map_mul, map_add, map_sub, map_zero, PowerSeries.map_C,
    bernardi_map_rescale, bernardiTaylor_map]

theorem reciprocalRight_map :
    PowerSeries.map (PowerSeries.map f) (reciprocalRight σ u v) =
      reciprocalRight (PowerSeries.map f σ) (f u) (f v) := by
  simp only [reciprocalRight, map_mul, map_add, map_sub, map_neg, PowerSeries.map_C,
    bernardi_map_rescale, bernardi_map_derivative, bernardiTaylor_map]

theorem reciprocalFactor_map_eq_iff :
    PowerSeries.map (PowerSeries.map f) (reciprocalLeft σ u v) =
      PowerSeries.map (PowerSeries.map f) (reciprocalRight σ u v) ↔
    ReciprocalFactor (PowerSeries.map f σ) (f u) (f v) := by
  rw [reciprocalLeft_map, reciprocalRight_map]
  rfl

theorem reciprocalFactor_map (h : ReciprocalFactor σ u v) :
    ReciprocalFactor (PowerSeries.map f σ) (f u) (f v) :=
  (reciprocalFactor_map_eq_iff f σ u v).mp
    (congrArg (PowerSeries.map (PowerSeries.map f)) (show reciprocalLeft σ u v = reciprocalRight σ u v from h))

end Q484.Height
