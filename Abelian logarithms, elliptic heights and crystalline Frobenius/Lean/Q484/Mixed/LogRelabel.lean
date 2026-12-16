import Q484.Mixed.DivisionDisk
import Q484.Mixed.ExpRelabel
import Q484.Mixed.LogSmall
import Q484.Geometry.LocalNorm

namespace Q484.Mixed
open NormedSpace Filter Topology

theorem NormalizedLog.relabel {K F : Type} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] [NontriviallyNormedField F] [CharZero F]
    [CompleteSpace F] {p : ℕ} [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    {embed : K →+* F} {f : Kˣ →* Multiplicative F} (h : NormalizedLog p embed f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : Kˣ, ‖embed (x : K) - 1‖ < ε →
      ∀ N : ℕ, ¬ p ∣ N → ∀ b : Fˣ, (b : F) ^ N = embed (x : K) →
      ∃ δ : Fˣ, δ ^ N = 1 ∧ ∀ (j : ℤ) (ζ : Fˣ),
        (ζ ^ N = 1 → (ζ * δ ^ j) ^ N = 1) ∧
        (ζ : F) * (b : F) ^ j = ((ζ * δ ^ j : Fˣ) : F) *
          exp (j • ((f x).toAdd / (N : F))) := by
  obtain ⟨hultra,_,hsmall,_⟩ := Q484.Geometry.local_norm p F
  letI : IsUltrametricDist F := hultra
  obtain ⟨ε,hε,hs⟩ := h.small (Metric.eball_mem_nhds (0 : F)
    (expSeries_radius_pos_prime hp.out hsmall))
  refine ⟨ε,hε,?_⟩
  intro x hx N hN b hb
  obtain ⟨hm,he⟩ := hs x hx
  let d : expDisk hp.out hsmall := ⟨(f x).toAdd, by
    simpa only [mem_expDisk, Metric.mem_eball, edist_zero_right] using hm⟩
  have eq : N • ((expDiskDiv hp.out hsmall hN d) : F) = (f x).toAdd :=
    congrArg Subtype.val (expDiskDiv_nsmul hp.out hsmall hN d)
  exact analytic_receiving_relabel _ (expDisk_bound hp.out hsmall)
    (expDiskDiv hp.out hsmall hN d) N b (by rw [eq, he, hb])

end Q484.Mixed
