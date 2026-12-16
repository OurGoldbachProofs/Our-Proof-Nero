import Q484.Rank.GanzDetector
import Q484.Rank.GanzConnected

namespace Q484.Rank
open Q484.Geometry
open scoped CategoryTheory.MonObj

/-- The inclusion of connected components needed from Ganz, §3.1,
pp. 12–13, after clearing the denominators of an annihilator basis. -/
def ganzKernelIntersection (P : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K] : Prop :=
  letI := baseTopology P K
  ∀ z : P.points, ∃ (n : ℕ) (s : Fin n → endRing P K),
    (∀ i, ∃ m : ℕ, 0 < m ∧ m • (s i).val (P.extend K z) = 0) ∧
    ∀ T : Set (P.pointsOver K), (0 : P.pointsOver K) ∈ T → IsPreconnected T →
      (∀ y ∈ T, ∀ i, (s i).val y = 0) →
      T ⊆ closure (AddSubgroup.zmultiples (P.extend K z) : Set (P.pointsOver K))

theorem ganz_detector_of_kernel (P : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]
    (hc : letI := baseTopology P K
          ConnectedSpace (P.pointsOver K))
    (h : ganzKernelIntersection P K) : ganzDetector P K := by
  letI := baseTopology P K
  letI := hc
  intro z hn
  obtain ⟨n, s, hs, hker⟩ := h z
  by_cases he : ∃ i, s i ≠ 0
  · obtain ⟨i, hi⟩ := he
    exact ⟨s i, hi, hs i⟩
  · push Not at he
    apply False.elim
    apply hn
    intro y
    exact hker Set.univ (Set.mem_univ _) isPreconnected_univ
      (fun x _ i => by rw [he i]; rfl) (Set.mem_univ y)

theorem ganz_detector_algebraicClosure (P : AbelianVariety ℚ)
    (h : ganzKernelIntersection P (AlgebraicClosure ℚ)) :
    ganzDetector P (AlgebraicClosure ℚ) :=
  ganz_detector_of_kernel P _ (ganzConnected P) h

end Q484.Rank
