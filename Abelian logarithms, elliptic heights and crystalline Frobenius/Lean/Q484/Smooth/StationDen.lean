import Q484.Smooth.Ideal

namespace Q484.Smooth

variable {R K T I J : Type*} [CommRing R] [CommRing K] [Algebra R K]
  {D E : Ideal R}

theorem IdealClears.add {x y : K} (hx : IdealClears D x) (hy : IdealClears D y) :
    IdealClears D (x + y) := by
  intro a ha
  obtain ⟨b, hb⟩ := hx a ha
  obtain ⟨c, hc⟩ := hy a ha
  exact ⟨b + c, by rw [mul_add, hb, hc, map_add]⟩

theorem stationDen (s : Finset T) (v : T → K) (A : T → Matrix I J K)
    (C : Matrix I J K) (hv : ∀ k ∈ s, IdealClears D (v k))
    (ha : ∀ k ∈ s, ∀ i j, IdealClears E (A k i j))
    (hc : ∀ i j, IdealClears (D ^ 2) (C i j)) (i : I) (j : J) :
    IdealClears (D ^ 2 * E) (((∑ k ∈ s, v k • A k) + C) i j) := by
  rw [Matrix.add_apply, Matrix.sum_apply]
  refine IdealClears.add (IdealClears.sum ?_) ((hc i j).restrict Ideal.mul_le_left)
  intro k hk
  rw [Matrix.smul_apply, smul_eq_mul]
  have hd : D ^ 2 ≤ D := by rw [pow_two]; exact Ideal.mul_le_left
  exact ((hv k hk).restrict hd).mul (ha k hk i j)

end Q484.Smooth
