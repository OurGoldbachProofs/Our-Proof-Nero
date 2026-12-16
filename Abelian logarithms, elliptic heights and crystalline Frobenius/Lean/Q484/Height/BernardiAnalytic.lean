import Q484.Height.BernardiAnalyticEquation
import Q484.Height.BernardiAnalyticDiff
import Q484.Height.BernardiInvariant

namespace Q484.Height
open PowerSeries Filter Topology Q484.Signed

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]

structure BernardiAnalytic (E : WeierstrassCurve K) where
  T : PowerSeries K
  W : PowerSeries K
  t : K → K
  w : K → K
  zero_t : t 0 = 0
  zero_w : w 0 = 0
  punctured : ∀ᶠ z in 𝓝 (0 : K), z ≠ 0 → w z ≠ 0
  values : ∀ᶠ z in 𝓝 (0 : K), SeriesValue z T (t z) ∧ SeriesValue z W (w z) ∧
    w z = (t z)^3 + E.a₂*(t z)^2*w z + E.a₄*t z*(w z)^2 + E.a₆*(w z)^3 ∧
    ∃ a b, SeriesValue z (derivative T) a ∧ SeriesValue z (derivative W) b ∧
      a*w z-t z*b = -2*w z

variable {E : WeierstrassCurve K}

noncomputable def BernardiAnalytic.toInvariant (d : BernardiAnalytic E) :
    BernardiInvariant E where
  t := d.T
  w := d.W
  zero_t := (bernardi_series_zero d.values.self_of_nhds.1).trans d.zero_t
  zero_w := (bernardi_series_zero d.values.self_of_nhds.2.1).trans d.zero_w
  nonzero := by
    have h : ∀ᶠ z in 𝓝[≠] (0 : K), ∃ b, SeriesValue z d.W b ∧ b ≠ 0 := by
      filter_upwards [d.punctured.filter_mono nhdsWithin_le_nhds,
        d.values.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hn hv hz
      exact ⟨d.w z,hv.2.1,hn hz⟩
    obtain ⟨z,b,hb,hn⟩ := h.exists
    intro e
    rw [e] at hb
    apply hn
    exact hb.1.unique (by simp)
  equation := by
    apply bernardi_analytic_equation
    filter_upwards [d.values] with z hz
    exact ⟨d.t z,d.w z,hz.1,hz.2.1,hz.2.2.1⟩
  invariant := by
    apply bernardi_analytic_diff
    filter_upwards [d.values] with z hz
    obtain ⟨a,b,ha,hb,he⟩ := hz.2.2.2
    exact ⟨d.t z,d.w z,a,b,hz.1,hz.2.1,ha,hb,he⟩

end Q484.Height
