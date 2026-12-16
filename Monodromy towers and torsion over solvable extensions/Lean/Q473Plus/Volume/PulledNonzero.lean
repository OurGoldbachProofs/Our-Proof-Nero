import Q473Plus.Volume.KaehlerCoordinates

namespace Q473Plus.Volume.Cartier

theorem pulled_coordinates_ne_zero {d : ℕ} {K L R S : Type}
    [Field K] [Field L] [CommRing R] [CommRing S] [Algebra ℂ K] [Algebra K L]
    [Algebra R L] [Algebra R S] (inj : Function.Injective (algebraMap R S))
    (B : Module.Basis (Fin d) K (KaehlerDifferential ℂ K)) (x : Fin d → K)
    (h : ∀ i, KaehlerDifferential.D ℂ K (x i) = B i) (y : Fin d → R)
    (pullback : ∀ i, algebraMap R L (y i) = algebraMap K L (x i)) :
    ∀ i, algebraMap R S (y i) ≠ 0 := by
  intro i e
  have hy : y i = 0 := inj (e.trans (map_zero _).symm)
  have hx : x i = 0 := by
    apply (algebraMap K L).injective
    rw [← pullback i, hy, map_zero, map_zero]
  have hc := coordinateDerivation_self B x h i
  rw [hx, map_zero] at hc
  exact zero_ne_one hc

end Q473Plus.Volume.Cartier
