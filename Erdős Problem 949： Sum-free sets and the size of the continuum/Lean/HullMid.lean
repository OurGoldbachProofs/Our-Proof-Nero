import LemmaOne

namespace E949
variable {ι : Type} {D : Set (ι → ℚ)} {x z w : ι → ℚ}

theorem dyHull_mid (hz : z ∈ dyHull (insert x D)) (hw : w ∈ dyHull (insert x D)) :
    mid z w ∈ dyHull (insert x D) := by
  obtain ⟨_,hz'⟩ := dyHull_mix.mp hz
  obtain ⟨_,hw'⟩ := dyHull_mix.mp hw
  exact dyHull_mix.mpr ⟨_,Mix.pair hz' hw'⟩

theorem Mix.zero_mass {a : ℚ} (h : Mix x D z a)
    (closed : ∀ u ∈ D, ∀ v ∈ D, mid u v ∈ D) (ha : a = 0) : z ∈ D := by
  induction h with
  | point => norm_num at ha
  | offset hu => exact hu
  | pair hu hv ih ik =>
    exact closed _ (ih (by linarith [hu.bounds.1,hv.bounds.1]))
      _ (ik (by linarith [hu.bounds.1,hv.bounds.1]))

theorem dyHull_zero {ξ : ι} (hx : x ξ ≠ 0) (hD : ∀ u ∈ D, u ξ = 0)
    (closed : ∀ u ∈ D, ∀ v ∈ D, mid u v ∈ D)
    (hz : z ∈ dyHull (insert x D)) (zero : z ξ = 0) : z ∈ D := by
  obtain ⟨a,ha⟩ := dyHull_mix.mp hz
  rw [ha.outside ξ hD] at zero
  exact ha.zero_mass closed ((mul_eq_zero.mp zero).resolve_right hx)

theorem dyHull_vanish {i : ι} (hx : x i = 0) (hD : ∀ u ∈ D, u i = 0)
    (hz : z ∈ dyHull (insert x D)) : z i = 0 := by
  obtain ⟨_,ha⟩ := dyHull_mix.mp hz
  rw [ha.outside i hD,hx,mul_zero]

#print axioms dyHull_mid
#print axioms dyHull_zero
#print axioms dyHull_vanish
end E949
