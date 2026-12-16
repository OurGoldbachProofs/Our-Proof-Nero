import Q484.Height.BernardiActualOrigin
import Q484.Height.BernardiProjectiveT
import Q484.Height.BernardiPointInverse

namespace Q484.Height
open Filter Topology Q484.Signed
open scoped Classical

variable (W : WeierstrassCurve.Affine ℤ) (p : ℕ) [Fact p.Prime]
    {P : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) P)

noncomputable def bernardiActualLog (A : (W.map (Int.castRingHom ℚ_[p])).Point) : ℚ_[p] :=
  bernardiInverseT p (bernardiChartMap (algebraMap ℚ ℚ_[p]) d)
    (bernardiProjectiveT W p (bernardiActualX W p A) (bernardiActualY W p A))

variable [TopologicalSpace (W.map (Int.castRingHom ℚ_[p])).Point]

def BernardiOrigin : Prop :=
  (∀ᶠ A in 𝓝 0, A ≠ 0 → bernardiActualY W p A ≠ 0) ∧
    Tendsto (fun A => bernardiActualX W p A / bernardiActualY W p A) (𝓝 0) (𝓝 0) ∧
    Tendsto (fun A => (bernardiActualY W p A)⁻¹) (𝓝 0) (𝓝 0)

theorem bernardi_actual_log (origin : BernardiOrigin W p) :
    Tendsto (bernardiActualLog W p d) (𝓝 0) (𝓝 0) ∧
    ∀ᶠ A in comap (bernardiActualPoint W p) (𝓝 0), A ≠ 0 →
      ∃ b : ℚ_[p], b = ((bernardiY A + ((W.a₁ : ℚ)*bernardiX A + W.a₃)/2 : ℚ) : ℚ_[p]) ∧
        (bernardiAnalyticBuild (bernardiChartMap (algebraMap ℚ ℚ_[p]) d)).t
          (bernardiActualLog W p d (bernardiActualPoint W p A))*b = -(bernardiX A : ℚ_[p]) ∧
        (bernardiAnalyticBuild (bernardiChartMap (algebraMap ℚ ℚ_[p]) d)).w
          (bernardiActualLog W p d (bernardiActualPoint W p A))*b = -1 := by
  have ho := bernardi_actual_origin W p origin
  constructor
  · obtain ⟨hc,hz,_⟩ := bernardiInverseT_spec p (bernardiChartMap (algebraMap ℚ ℚ_[p]) d)
    have ht := bernardi_projective_t_tendsto W p origin.2.1 origin.2.2
    have he := hc.tendsto.comp ht
    rw [hz] at he
    exact he
  filter_upwards [ho.1,(bernardi_point_inverse W p d ho).2] with A hy h ha
  have e : bernardiActualLog W p d (bernardiActualPoint W p A) = bernardiPointInverse W p d A := by
    obtain ⟨hA,eA⟩ := bernardiActualPoint_coordinates W p A ha
    unfold bernardiActualLog bernardiPointInverse
    rw [eA]
    change bernardiInverseT p _ (bernardiProjectiveT W p (bernardiX A : ℚ_[p])
      (bernardiY A : ℚ_[p])) = _
    rw [bernardi_projective_t W p _ _ (by exact_mod_cast hy ha)]
    simp [bernardiAffineY,ha]
  rw [e]
  exact h ha

end Q484.Height
