import Q484.Spectral.StationHull

namespace Q484.Spectral

noncomputable def stationSet (s : ℕ) (U η : ℝ) : Set (ℝ × ℝ) :=
  insert (0,0) (insert (1,0) (Set.range fun i : Fin s =>
    stationPoint η (stationAbscissa s U (i.val + 1))))

theorem stationTriangle {s : ℕ} {U : ℝ} (hs : 0 < s) (hu : 8 ≤ U) (hsize : (s : ℝ) ≤ U)
    (η : ℝ) :
    convexHull ℝ (stationSet s U η) =
      convexHull ℝ {(0,0),(1,0),stationPoint η (1/2)} := by
  have bounds := stationAbscissa_bounds hs hu hsize
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_convexHull ℝ _)
    intro p hp
    simp only [stationSet, Set.mem_insert_iff, Set.mem_range] at hp
    rcases hp with rfl | rfl | ⟨i, rfl⟩
    · exact subset_convexHull ℝ _ (by simp)
    · exact subset_convexHull ℝ _ (by simp)
    obtain ⟨hx, _, hx'⟩ := bounds.2.2.1 i.val i.isLt
    let x := stationAbscissa s U (i.val + 1)
    have eq : stationPoint η x =
        (1 - 2*x) • ((0,0) : ℝ × ℝ) + (2*x) • stationPoint η (1/2) := by
      ext <;> simp [stationPoint] <;> ring
    change stationPoint η x ∈ _
    rw [eq]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (by unfold x; linarith) (by unfold x; positivity)
      (sub_add_cancel _ _)
  · apply convexHull_mono
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · simp [stationSet]
    · simp [stationSet]
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        ⟨⟨s-1, by omega⟩, by simp [Nat.sub_add_cancel hs, bounds.2.1]⟩)

theorem stationTriangleScale {s : ℕ} {U : ℝ} (hs : 0 < s) (hu : 8 ≤ U)
    (hsize : (s : ℝ) ≤ U) (η : ℝ) (Δ : Set (ℝ × ℝ) → ℝ)
    (hull : ∀ A B, convexHull ℝ A = convexHull ℝ B → Δ A = Δ B)
    (triple : ∀ p q r, Δ {p,q,r} =
      (cartesianLength p q + cartesianLength r p + cartesianLength q r) / 2) :
    Δ (stationSet s U η) = idealStation η (1/2) := by
  rw [hull _ _ (stationTriangle hs hu hsize η), triple]
  norm_num [cartesianLength, stationPoint, idealStation]

theorem stationTriangleValue {η γ : ℝ}
    (hg : γ = (Real.sqrt (1 + 4 * η^2) - 1) / 2) :
    idealStation η (1/2) = 1 + γ := by
  have h : Real.sqrt ((1/2 : ℝ)^2 + (2 * η * (1/2))^2) =
      Real.sqrt (1 + 4 * η^2) / 2 := by
    rw [show (1/2 : ℝ)^2 + (2 * η * (1/2))^2 = (1 + 4 * η^2) / 4 by ring,
      Real.sqrt_div (by positivity), show Real.sqrt 4 = 2 by norm_num]
  unfold idealStation
  rw [show (1 : ℝ) - 1/2 = 1/2 by norm_num, h, hg]
  ring

end Q484.Spectral

