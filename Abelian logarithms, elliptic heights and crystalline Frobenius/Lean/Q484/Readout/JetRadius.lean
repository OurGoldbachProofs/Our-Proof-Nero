import Q484.Readout.AlgebraicJet
import Q484.Readout.QuantitativeWords
import Q484.Readout.RadialCauchy
import Q484.Readout.HomogeneousSum

open Filter Topology
namespace Q484.Readout

variable {F R : Type} [Field F] {d : ℕ}

/-- One radius is enough for the whole polydisk. Only the germ of
the differential equations is needed to identify the coefficients. -/
theorem algebraicJet_radius (σ : F →+* ℂ)
    (D : Fin d → R → R) (ev : R → F) (f : R → (Fin d → ℂ) → ℂ)
    (h0 : ∀ s, f s 0 = σ (ev s))
    (hD : ∀ (z : Fin d → ℂ) s, ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun u : ℂ => f s (u • z)) (∑ i, z i * f (D i s) (t • z)) t)
    (s : R) (ha : AnalyticAt ℂ (f s) 0) {ρ W : ℝ}
    (hd : DifferentiableOn ℂ (f s) (Metric.ball 0 ρ))
    (hb : ∀ w ∈ Metric.ball (0 : Fin d → ℂ) ρ, ‖f s w‖ ≤ W)
    (z : Fin d → ℂ) (hz : ‖z‖ < ρ) :
    HasSum (fun k => σ (algebraicJet D ev s k) * ∏ i, z i ^ k i) (f s z) := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨r,hzr,hr⟩ := exists_between hz
  let a := fun w : Σ n : ℕ, Fin n → Fin d =>
    σ (ev (wordDeriv D w.2 s)) / (w.1.factorial : ℂ)
  have he (n : ℕ) (v : Fin d → ℂ) :
      (∑ u : Fin n → Fin d, a ⟨n,u⟩ * ∏ j, v (u j)) = p n (fun _ => v) := by
    rw [directional_taylor hp v n, directionalJet f D v (hD v) n s, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro u _
    rw [h0]
    exact div_mul_eq_mul_div _ _ _
  have hpos := (norm_nonneg z).trans_lt hzr
  have hs := collectWords_summable a hpos (W := W)
    (fun n v hv => by rw [he]; exact radial_cauchy hp hd hb hpos hr v hv n) z hzr
  have hx := homogeneousSum a z hs
    ((radial_hasSum hp hd z hz).congr_fun (fun n => he n z))
  refine hx.congr_fun ?_
  intro k
  rw [collectWords_eq_wordCoefficient]
  simp only [algebraicJet, wordCoefficient, map_sum, apply_ite σ, map_zero, map_div₀,
    map_natCast, a]

end Q484.Readout
