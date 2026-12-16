import Q484.Height.BernardiActualLog

namespace Q484.Height
open Filter Topology

theorem bernardi_actual_topology (W : WeierstrassCurve.Affine ℤ) (p : ℕ) [Fact p.Prime]
    [TopologicalSpace (W.map (Int.castRingHom ℚ_[p])).Point]
    (x y z : (W.map (Int.castRingHom ℚ_[p])).Point → ℚ_[p])
    (cx : ContinuousAt x 0) (cy : ContinuousAt y 0) (cz : ContinuousAt z 0)
    (hx : x 0 = 0) (hy : y 0 ≠ 0) (hz : z 0 = 0)
    (lift : ∀ᶠ A in 𝓝 0, A ≠ 0 → z A ≠ 0 ∧
      x A = bernardiActualX W p A * z A ∧ y A = bernardiActualY W p A * z A) :
    BernardiOrigin W p := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [cy.eventually_ne hy, lift] with A ny h ha
    intro e
    exact ny (by rw [(h ha).2.2, e, zero_mul])
  · have ht := (cx.div cy hy).tendsto
    change Tendsto (fun A => x A / y A) (𝓝 0) (𝓝 (x 0 / y 0)) at ht
    rw [hx, zero_div] at ht
    apply ht.congr'
    filter_upwards [lift] with A h
    by_cases ha : A = 0
    · subst A
      simp [hx, show bernardiActualX W p 0 = 0 from rfl]
    obtain ⟨nz, ex, ey⟩ := h ha
    rw [ex, ey, mul_div_mul_right _ _ nz]
  · have ht := (cz.div cy hy).tendsto
    change Tendsto (fun A => z A / y A) (𝓝 0) (𝓝 (z 0 / y 0)) at ht
    rw [hz, zero_div] at ht
    apply ht.congr'
    filter_upwards [lift] with A h
    by_cases ha : A = 0
    · subst A
      simp [hz, show bernardiActualY W p 0 = 0 from rfl]
    obtain ⟨nz, _, ey⟩ := h ha
    rw [ey, ← one_div, ← mul_div_mul_right (1 : ℚ_[p]) (bernardiActualY W p A) nz, one_mul]

end Q484.Height
