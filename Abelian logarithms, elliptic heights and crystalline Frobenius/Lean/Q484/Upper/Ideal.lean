import Q484.Spectral.HalfPerimeter

namespace Q484.Upper
open Real Q484.Spectral

structure IdealEdges {s d t : ℕ} {Ω : Type} (φ : Ω → SiteTensor s d t → ℝ)
    (a U : ℝ) (x : ℕ → ℝ) where
  ω : Ω
  bit : Fin t → Fin s → (Fin 2 → Fin 2 → Fin 2 → ℂ) → ℝ
  data : Fin t → (Fin d → Fin d → ℂ) → ℝ
  Δ : Set (ℝ × ℝ) → ℝ
  pair : ∀ p q, Δ {p,q} = (cartesianLength p q + cartesianLength q p) / 2
  triple : ∀ p q r, Δ {p,q,r} =
      (cartesianLength p q + cartesianLength r p + cartesianLength q r) / 2
  mult : ∀ B D, φ ω (identityEdgeProduct B D) =
      ∏ k, (∏ i, bit k i (B k i)) * data k (D k)
  hbit : ∀ k i, 0 < bit k i sharedBit ∧
      a * (log (bit k i sharedBit) / log 2) =
        Δ {(0,0),(1,0),stationPoint (U^20)⁻¹ (x (i.val+1))}
  hdata : ∀ k, 0 < data k (sharedData d) ∧
      a * (log (data k (sharedData d)) / log 2) =
        Δ {(0,0),(1,0)} * (log d / log 2)
  bounded : BddAbove (Set.range fun w =>
      a * (log (φ w (grouped s d t (identityPower s d t))) / log 2))

theorem IdealEdges.bound {s d t : ℕ} {Ω : Type} {φ : Ω → SiteTensor s d t → ℝ}
    {a U : ℝ} {x : ℕ → ℝ} (I : IdealEdges φ a U x) (ha : 0 < a) :
    (t : ℝ) * ((∑ j ∈ Finset.range s, idealStation (U ^ 20)⁻¹ (x (j+1))) +
      log d / log 2) ≤ planeValue φ a (identityPower s d t) := by
  obtain ⟨hb, hd⟩ := halfPerimeter_edges a ha I.bit I.data x U I.Δ I.pair I.triple
    I.hbit I.hdata
  rw [← Fin.sum_univ_eq_sum_range (fun j => idealStation (U^20)⁻¹ (x (j+1))) s]
  exact identityPlaneLower φ I.ω a ha I.bit I.data I.mult
    (fun i => idealStation (U^20)⁻¹ (x (i.val+1))) _ hb hd I.bounded

end Q484.Upper
