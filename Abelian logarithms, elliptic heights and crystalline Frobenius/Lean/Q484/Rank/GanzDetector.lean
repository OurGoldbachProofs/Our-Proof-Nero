import Q484.Rank.RationalMatrixRows
import Q484.Rank.PowerCoordinates

namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

/-- Consequence of the description of the connected cyclic closure in
Ganz, §3.1, pp. 12–13. The detecting endomorphism is integral after
clearing denominators. Its value at the given point is torsion. -/
def ganzDetector (P : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K] : Prop :=
  letI := baseTopology P K
  ∀ z : P.points,
    ¬ Dense (AddSubgroup.zmultiples (P.extend K z) : Set (P.pointsOver K)) →
    ∃ s : endRing P K, s ≠ 0 ∧ ∃ m : ℕ, 0 < m ∧ m • s.val (P.extend K z) = 0

theorem ganz_detect_row (A P : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]
    {I : Type} [DecidableEq I] (π : I → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : I => A.variety) P.variety π))
    (hg : ganzDetector P K) (z : P.points)
    (hnd : letI := baseTopology P K
           ¬ Dense (AddSubgroup.zmultiples (P.extend K z) : Set (P.pointsOver K))) :
    ∃ f ∈ canonicalRows A K I, f ≠ 0 ∧ ∃ m : ℕ, 0 < m ∧
      m • f (powerEquiv A P K π h (P.extend K z)) = 0 := by
  obtain ⟨s, hs, m, hm, hz⟩ := hg z hnd
  let e := powerEquiv A P K π h
  let q := e.toAddMonoidHom.comp (s.val.comp e.symm.toAddMonoidHom)
  have hq (y : P.pointsOver K) : q (e y) = e (s.val y) := by
    change e (s.val (e.symm (e y))) = _
    rw [AddEquiv.symm_apply_apply]
  have hrow : ∃ i, (detectorProjection i).comp q ≠ 0 := by
    by_contra! he
    apply hs
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro y
    change s.val y = 0
    apply e.injective
    rw [← hq, map_zero]
    funext i
    exact DFunLike.congr_fun (he i) (e y)
  obtain ⟨i, hi⟩ := hrow
  refine ⟨_, rationalMatrixRows A P K π h s i, hi, m, hm, ?_⟩
  change m • detectorProjection i (q (e (P.extend K z))) = 0
  rw [hq, ← map_nsmul, ← map_nsmul, hz, map_zero, map_zero]

end Q484.Rank
