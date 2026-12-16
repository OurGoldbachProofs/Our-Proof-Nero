import Q484.Spectral.StationEmbedding
import Q484.Spectral.StationH
import Q484.Spectral.PlaneImage

namespace Q484.Spectral
open Real
open scoped Classical
noncomputable section

/-- Restriction of the whole-plane compatibility law in ATG 1.1 to
positive-scale placements. The added legs are all one-dimensional. -/
structure WholePlane (Δ : Set (ℝ × ℝ) → ℝ) where
  atSites : ∀ (S : Type) [Fintype S] (p : S → ℝ × ℝ),
    Function.Injective p → 0 < Δ (Set.range p) → OrdinarySystem S
  adjoin : ∀ (S T : Type) [Fintype S] [Fintype T]
    (p : S → ℝ × ℝ) (q : S ⊕ T → ℝ × ℝ)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (ap : 0 < Δ (Set.range p)) (aq : 0 < Δ (Set.range q)),
    (∀ i, q (.inl i) = p i) →
    ∀ (D : S ⊕ T → Type) [∀ i, Fintype (D i)],
      (∀ i : T, Unique (D (.inr i))) →
      ∀ V : (∀ i : S, D (.inl i)) → ℂ, V ≠ 0 →
      Δ (Set.range q) * (log ((atSites _ q hq aq).value D
        (fun x => V (fun i => x (.inl i)))) / log 2) =
      Δ (Set.range p) * (log ((atSites _ p hp ap).value
        (fun i => D (.inl i)) V) / log 2)

variable {s : ℕ} {U : ℝ} {Δ : Set (ℝ × ℝ) → ℝ}

theorem projectedScale (hs : 0 < s) (hu : 40 ≤ U) (hsize : (s : ℝ) ≤ U)
    (hull : ∀ A B, convexHull ℝ A = convexHull ℝ B → Δ A = Δ B) :
    Δ (Set.range (extendedPosition s U)) = Δ (Set.range (chainPosition s U)) := by
  rw [extendedPosition_range, chainPosition_range]
  exact stationHull_scale hs (by linarith : 8 ≤ U) hsize _
    (by simp [stationSet]) (by simp [stationSet]) Δ hull

theorem WholePlane.station {d t : ℕ} (F : WholePlane Δ)
    (hs : 0 < s) (hu : 40 ≤ U) (hsize : (s : ℝ) ≤ U)
    (hull : ∀ A B, convexHull ℝ A = convexHull ℝ B → Δ A = Δ B)
    (ap : 0 < Δ (Set.range (chainPosition s U)))
    (aq : 0 < Δ (Set.range (extendedPosition s U))) :
    ∀ V : SiteTensor s d t,
      (F.atSites _ (extendedPosition s U) (extendedPosition_injective hs hu hsize) aq).value
        (extendedBasis s d t) (extendTensor V) =
      (F.atSites _ (chainPosition s U) (chainPosition_injective hs hu hsize) ap).value
        (siteBasis s d t) V := by
  refine stationExtensionH hs (by linarith : 8 ≤ U) hsize (stationSet s U (U^20)⁻¹)
    (by simp [stationSet]) (by simp [stationSet]) Δ hull
    (by rwa [← chainPosition_range]) _ _ ?_
  intro V hv
  have h := F.adjoin (ChainSites s) (Fin s) (chainPosition s U) (extendedPosition s U)
    (chainPosition_injective hs hu hsize) (extendedPosition_injective hs hu hsize)
    ap aq (fun _ => rfl) (extendedBasis s d t) (fun _ => inferInstanceAs (Unique Unit)) V hv
  rw [← extendedPosition_range, ← chainPosition_range]
  exact h

end
end Q484.Spectral
