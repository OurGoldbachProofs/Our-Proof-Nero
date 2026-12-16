import Q484.Height.BernardiLie
import Q484.Height.BernardiLogPoint

namespace Q484.Signed
open Q484.Height Filter Topology PowerSeries WeierstrassCurve.Affine

variable (W : WeierstrassCurve.Affine ℤ)

private theorem bernardiShortNonsingular (hW : W.Δ ≠ 0) (K : Type*) [Field K] [CharZero K]
    (x y : ℚ) (h : (W.map (Int.castRingHom ℚ)).Nonsingular x y) :
    ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.Nonsingular
      (x : K) ((y + ((W.a₁ : ℚ)*x + W.a₃)/2 : ℚ) : K) := by
  letI := bernardi_curve_elliptic W hW K
  have eq := (bernardi_complete_square W x y).mp h.1
  rw [equation_iff] at eq
  have ec := congrArg (algebraMap ℚ K) eq
  rw [← equation_iff_nonsingular, equation_iff]
  generalize y + ((W.a₁ : ℚ)*x + W.a₃)/2 = b at ec ⊢
  simp only [map_add, map_mul, map_pow, map_neg, map_sub] at ec
  exact ec

noncomputable def bernardiShortPoint (hW : W.Δ ≠ 0) (K : Type*) [Field K] [CharZero K] :
    (W.map (Int.castRingHom ℚ)).Point →
      ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.Point
  | .zero => .zero
  | .some x y h => .some _ _ (bernardiShortNonsingular W hW K x y h)

theorem bernardi_chart_atPoint (p : ℕ) [Fact p.Prime] (hW : W.Δ ≠ 0)
    {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (loc : (W.map (Int.castRingHom ℚ)).Point →+ G)
    (l : G → ℚ_[p]) (hl : Tendsto l (𝓝 0) (𝓝 0))
    (localChart : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℚ_[p])))
    {P : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) P)
    (chart : ∀ᶠ A in comap loc (𝓝 0), A ≠ 0 →
      ∃ b : ℚ_[p], b = ((bernardiY A + ((W.a₁ : ℚ)*bernardiX A + W.a₃)/2 : ℚ) : ℚ_[p]) ∧
        localChart.t (l (loc A))*b = -(bernardiX A : ℚ_[p]) ∧
        localChart.w (l (loc A))*b = -1) :
    ∀ᶠ A in comap loc (𝓝 0), A ≠ 0 → l (loc A) ≠ 0 ∧
      (bernardiChartMap (algebraMap ℚ ℚ_[p]) d).atPoint (l (loc A))
        (bernardiShortPoint W hW ℚ_[p] A) := by
  have ht : Tendsto loc (comap loc (𝓝 0)) (𝓝 0) := tendsto_comap
  obtain ⟨et,ew⟩ := localChart.toInvariant.identify (bernardiChartMap (algebraMap ℚ ℚ_[p]) d)
  filter_upwards [chart,(hl.comp ht).eventually localChart.values] with A hc hv hn
  obtain ⟨b,hb,tx,wy⟩ := hc hn
  have nb : b ≠ 0 := by intro h; simp [h] at wy
  have nz : l (loc A) ≠ 0 := by intro h; simp [h,localChart.zero_w] at wy
  have hx : localChart.t (l (loc A)) / localChart.w (l (loc A)) = (bernardiX A : ℚ_[p]) := by
    rw [(eq_div_iff nb).mpr tx, (eq_div_iff nb).mpr wy]
    field_simp
  have hy : (-1 : ℚ_[p]) / localChart.w (l (loc A)) =
      ((bernardiY A + ((W.a₁ : ℚ)*bernardiX A + W.a₃)/2 : ℚ) : ℚ_[p]) := by
    rw [(eq_div_iff nb).mpr wy, ← hb]
    field_simp
  refine ⟨nz,localChart.t (l (loc A)),localChart.w (l (loc A)),?_,?_,?_,?_⟩
  · rw [← et]
    exact hv.1
  · rw [← ew]
    exact hv.2.1
  · intro h
    simp [h] at wy
  · rw [hx,hy]
    cases A with
    | zero => exact (hn rfl).elim
    | some x y h => exact ⟨bernardiShortNonsingular W hW ℚ_[p] x y h,rfl⟩

end Q484.Signed

