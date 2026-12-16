import Q484.CrystalFull.TransportLogLift

namespace Q484.Crystal
universe u
variable {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
  (δ : Derivation R T T) (res : T →ₗ[R] R)

theorem transport_dlog_reduction (ex : ∀ x, res (δ x) = 0)
    {I : Ideal T} {J : Ideal R} (h : DividedPowers I) (g : DividedPowers J)
    (hg : g.IsDPMorphism h (algebraMap R T)) (nil : ∀ t ∈ I, IsNilpotent t)
    (y z u v : T) (q : ℕ) (hy : y*z = 1) (hu : u*v = 1)
    (cong : u-y^q ∈ J.map (algebraMap R T)) :
    res (v * δ u) = (q:R) * res (z * δ y) := by
  have hx : u*z^q-1 ∈ J.map (algebraMap R T) := by
    have he : (u-y^q)*z^q = u*z^q-1 := by rw [sub_mul,← mul_pow,hy,one_pow]
    rw [← he]
    exact Ideal.mul_mem_right _ _ cong
  have hi := hg.ideal_comp hx
  exact transport_dlog_lift δ res ex h y z u v q hy hu hi (compatiblePD_base h hg hx)
    (nil _ hi)

end Q484.Crystal
