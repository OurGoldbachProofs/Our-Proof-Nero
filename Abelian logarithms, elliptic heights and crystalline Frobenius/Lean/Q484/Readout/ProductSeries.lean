import Q484.Readout.SeriesAffine
import Q484.Readout.SeriesInflate
import Q484.Readout.IntegralSeries

namespace Q484.Readout
open Q484.Smooth
open scoped NumberField

variable {F T ρ : Type} [Field F] [NumberField F] {n d : ℕ}

/-- The same row has a rational additive coordinate and one chart for the
marking and each column. The test set may contain many embeddings. -/
theorem productSeries (σ : T → F →+* ℂ) (w : T → Fin d → ℂ)
    (I J : Ideal (𝓞 F)) (B : ℕ) (i : Fin d)
    (e : Option (Fin n) → Fin n ↪ Fin d)
    (x : F) (hx : IdealClears I x)
    (a : Option (Fin n) → ρ → (Fin n → ℕ) → F)
    (ha : ∀ j u, JetClears I J 1 B (a j u))
    (z : T → Unit ⊕ (Option (Fin n) × ρ) → ℂ)
    (h0 : ∀ t, z t (.inl ()) = σ t x + w t i)
    (hs : ∀ t j u, HasSum (fun k => σ t (a j u k) * ∏ l, w t (e j l) ^ k l)
      (z t (.inr (j,u)))) :
    ∀ u, IntegralSeries σ w I J B 1 (fun t => z t u) := by
  rintro (v | ⟨j,u⟩)
  · cases v
    refine ⟨affineJet x i, affineJet_clears J B i hx, fun t => ?_⟩
    change HasSum _ (z t (.inl ()))
    rw [h0 t]
    exact affineJet_hasSum x i (σ t) (w t)
  · exact ⟨inflateJet (e j) (a j u), (ha j u).inflate (e j), fun t =>
      inflateJet_hasSum (σ t) (e j) (a j u) (w t) (hs t j u)⟩

end Q484.Readout
