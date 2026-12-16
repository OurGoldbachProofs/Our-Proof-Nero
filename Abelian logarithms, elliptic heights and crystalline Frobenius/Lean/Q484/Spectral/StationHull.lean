import Q484.Spectral.ExtendedNetwork
import Q484.Spectral.HalfPerimeter
import Q484.Spectral.StationAbscissa

namespace Q484.Spectral

theorem horizontal_in_hull (S : Set (ℝ × ℝ)) (h0 : (0,0) ∈ S) (h1 : (1,0) ∈ S)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : (x,0) ∈ convexHull ℝ S := by
  have h := convex_convexHull ℝ S (subset_convexHull ℝ S h0) (subset_convexHull ℝ S h1)
    (sub_nonneg.mpr hx') hx (sub_add_cancel 1 x)
  simpa using h

theorem stationHull {s : ℕ} {U : ℝ} (hs : 0 < s) (hu : 8 ≤ U) (hsize : (s : ℝ) ≤ U)
    (S : Set (ℝ × ℝ)) (h0 : (0,0) ∈ S) (h1 : (1,0) ∈ S) :
    convexHull ℝ (S ∪ Set.range (fun i : Fin s =>
      (stationAbscissa s U (i.val + 1), (0 : ℝ)))) = convexHull ℝ S := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_convexHull ℝ S)
    rintro p (hp | ⟨i, rfl⟩)
    · exact subset_convexHull ℝ S hp
    obtain ⟨hx, _, hx'⟩ := (stationAbscissa_bounds hs hu hsize).2.2.1 i.val i.isLt
    exact horizontal_in_hull S h0 h1 _ hx (hx'.trans (by norm_num))
  · exact convexHull_mono (Set.subset_union_left)

theorem stationHull_scale {s : ℕ} {U : ℝ} (hs : 0 < s) (hu : 8 ≤ U) (hsize : (s : ℝ) ≤ U)
    (S : Set (ℝ × ℝ)) (h0 : (0,0) ∈ S) (h1 : (1,0) ∈ S)
    (Δ : Set (ℝ × ℝ) → ℝ) (hull : ∀ A B, convexHull ℝ A = convexHull ℝ B → Δ A = Δ B) :
    Δ (S ∪ Set.range (fun i : Fin s => (stationAbscissa s U (i.val + 1), (0 : ℝ)))) = Δ S :=
  hull _ _ (stationHull hs hu hsize S h0 h1)

theorem stationExtension {s d t : ℕ} {U : ℝ} (hs : 0 < s) (hu : 8 ≤ U)
    (hsize : (s : ℝ) ≤ U) (S : Set (ℝ × ℝ)) (h0 : (0,0) ∈ S) (h1 : (1,0) ∈ S)
    (Δ : Set (ℝ × ℝ) → ℝ) (hull : ∀ A B, convexHull ℝ A = convexHull ℝ B → Δ A = Δ B)
    (hΔ : 0 < Δ S) (φ : SiteTensor s d t → ℝ) (χ : ExtendedTensor s d t → ℝ)
    (extend : ∀ V, χ (extendTensor V) = φ V ^ (Δ S /
      Δ (S ∪ Set.range (fun i : Fin s => (stationAbscissa s U (i.val + 1), (0 : ℝ)))))) :
    ∀ V, χ (extendTensor V) = φ V := by
  intro V
  rw [extend, stationHull_scale hs hu hsize S h0 h1 Δ hull, div_self hΔ.ne', Real.rpow_one]

end Q484.Spectral

