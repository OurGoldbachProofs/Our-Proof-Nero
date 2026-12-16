import Q484.Crystal.AffineChart

namespace Q484.JointCrystal
open Filter Topology Q484.Crystal

theorem curveBoxSlopeAvoid {K α : Type*} [NormedField K] {l : Filter α}
    (W : WeierstrassCurve.Affine K) (T : α → W.Point)
    (hx : ∀ᶠ t in l, affineCoords W (T t) false ≠ 0)
    (hqx : Tendsto (fun t => (affineCoords W (T t) false)⁻¹) l (𝓝 0))
    (Z : W.Point) :
    ∀ᶠ t in l, affineCoords W (T t) false ≠ affineCoords W Z false := by
  by_cases h : affineCoords W Z false = 0
  · rwa [h]
  have ho : IsOpen ({(affineCoords W Z false)⁻¹} : Set K)ᶜ := isClosed_singleton.isOpen_compl
  have ha : ∀ᶠ u : K in 𝓝 0, u ≠ (affineCoords W Z false)⁻¹ :=
    ho.mem_nhds (show (0 : K) ≠ (affineCoords W Z false)⁻¹
      from Ne.symm (inv_ne_zero h))
  filter_upwards [hqx.eventually ha] with t ht
  exact fun e => ht (congrArg Inv.inv e)

theorem curveBoxSlopeNegEquation {K : Type*} [Field K]
    (W : WeierstrassCurve.Affine K) (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    (T : W.Point) (ht : T ≠ 0) :
    W.Equation (affineCoords W T false) (-(affineCoords W T true)) := by
  have he : W.Equation (affineCoords W T false) (affineCoords W T true) := by
    cases T with
    | zero => exact (ht rfl).elim
    | some x y h => exact h.1
  rw [WeierstrassCurve.Affine.equation_iff] at he ⊢
  simpa [h₁,h₃] using he

end Q484.JointCrystal

