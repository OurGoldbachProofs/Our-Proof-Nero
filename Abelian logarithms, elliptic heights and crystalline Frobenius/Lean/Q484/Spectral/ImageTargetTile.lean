import Q484.Spectral.ImageTarget

namespace Q484.Spectral
open Q484.Tensor

theorem ImageTarget.realizes.tile {T : ImageTarget} {f : ProbeImage} {a : ℝ}
    {p : ℝ × ℝ → T.Y} (h : T.realizes f a p)
    {r R : ℕ} (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (o : Fin r → Fin R) (hR : 0 < R) :
    T.realizes (f.tile x origin o hR) (R * a) (probeLocalMap x origin o p) where
  positive := mul_pos (Nat.cast_pos.mpr hR) h.positive
  metric u v := by
    change (R : ℝ) * f.metric (probeShift x origin o + (R : ℝ)⁻¹ • u)
      (probeShift x origin o + (R : ℝ)⁻¹ • v) = _
    rw [h.metric, mul_assoc] <;> rfl
  value S _ y D _ V := by
    change (R : ℝ) * f.cost S (fun i => probeShift x origin o + (R : ℝ)⁻¹ • y i) D V = _
    rw [h.value, mul_assoc] <;> rfl

theorem targetImages.tile {targets : Set ImageTarget} {f : ProbeImage}
    (h : targetImages targets f) {r R : ℕ} (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
    (o : Fin r → Fin R) (hR : 0 < R) : targetImages targets (f.tile x origin o hR) := by
  obtain ⟨T, hT, a, p, hp⟩ := h
  exact ⟨T, hT, R * a, probeLocalMap x origin o p, hp.tile x origin o hR⟩

end Q484.Spectral
