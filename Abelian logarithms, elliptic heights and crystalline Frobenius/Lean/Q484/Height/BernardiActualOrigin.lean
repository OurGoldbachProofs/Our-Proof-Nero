import Q484.Height.BernardiActualPoint

namespace Q484.Height
open Filter Topology WeierstrassCurve.Affine
open scoped Classical

variable (W : WeierstrassCurve.Affine ℤ) (p : ℕ) [Fact p.Prime]

noncomputable def bernardiActualX : (W.map (Int.castRingHom ℚ_[p])).Point → ℚ_[p]
  | .zero => 0
  | .some x _ _ => x

noncomputable def bernardiActualY : (W.map (Int.castRingHom ℚ_[p])).Point → ℚ_[p]
  | .zero => 0
  | .some _ y _ => y

theorem bernardiActualXY_map (A : (W.map (Int.castRingHom ℚ)).Point) :
    bernardiActualX W p (bernardiActualPoint W p A) = (bernardiX A : ℚ_[p]) ∧
    bernardiActualY W p (bernardiActualPoint W p A) = (bernardiY A : ℚ_[p]) := by
  by_cases ha : A = 0
  · subst A
    rw [map_zero, bernardiX_zero, bernardiY_zero, Rat.cast_zero]
    exact ⟨rfl,rfl⟩
  obtain ⟨_,h⟩ := bernardiActualPoint_coordinates W p A ha
  rw [h]
  exact ⟨rfl,rfl⟩

theorem bernardi_actual_origin [TopologicalSpace (W.map (Int.castRingHom ℚ_[p])).Point]
    (origin : (∀ᶠ A in 𝓝 0, A ≠ 0 → bernardiActualY W p A ≠ 0) ∧
      Tendsto (fun A => bernardiActualX W p A / bernardiActualY W p A) (𝓝 0) (𝓝 0) ∧
      Tendsto (fun A => (bernardiActualY W p A)⁻¹) (𝓝 0) (𝓝 0)) :
    (∀ᶠ A in comap (bernardiActualPoint W p) (𝓝 0), A ≠ 0 → bernardiY A ≠ 0) ∧
    Tendsto (fun A => (bernardiX A : ℚ_[p]) / (bernardiY A : ℚ_[p]))
      (comap (bernardiActualPoint W p) (𝓝 0)) (𝓝 0) ∧
    Tendsto (fun A => (bernardiY A : ℚ_[p])⁻¹)
      (comap (bernardiActualPoint W p) (𝓝 0)) (𝓝 0) := by
  have t : Tendsto (bernardiActualPoint W p)
      (comap (bernardiActualPoint W p) (𝓝 0)) (𝓝 0) := tendsto_comap
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [t.eventually origin.1] with A h
    intro ha hy
    apply h (fun e => ha (bernardiActualPoint_injective W p (e.trans (map_zero _).symm)))
    rw [(bernardiActualXY_map W p A).2, hy, Rat.cast_zero]
  · simpa only [Function.comp_def, fun A => (bernardiActualXY_map W p A).1,
      fun A => (bernardiActualXY_map W p A).2] using origin.2.1.comp t
  · simpa only [Function.comp_def, fun A => (bernardiActualXY_map W p A).2] using origin.2.2.comp t

end Q484.Height
