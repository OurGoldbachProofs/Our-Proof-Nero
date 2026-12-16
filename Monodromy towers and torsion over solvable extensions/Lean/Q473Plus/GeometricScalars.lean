import Q473Plus.IntegralScalar

namespace Q473Plus
open Matrix

theorem integral_centralizer {F G E : Type*} [Field F] [CharZero F] [Group G] [Ring E]
    {n : ℕ} (hn : n ≠ 0) (B : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F)
    (alt : ∀ x, B x x = 0) (w v : Fin n → F) (hw : B w v = 1)
    (ρ : G →* (Fin n → F) ≃ₗ[F] (Fin n → F))
    (full : ∀ e : (Fin n → F) ≃ₗ[F] (Fin n → F),
      (∀ x y, B (e x) (e y) = B x y) → ∃ g, ρ g = e)
    (T : E →+* Module.End F (Fin n → F)) (faithful : Function.Injective T)
    (desc : ∀ r, ∃ H : Subgroup G, H.index ≠ 0 ∧ ∀ g ∈ H, ∀ y,
      T r (ρ g y) = ρ g (T r y))
    (trace : ∀ r, ∃ t : ℤ, (LinearMap.toMatrix' (T r)).trace = t)
    (degree : ∀ r, ∃ d : ℤ, (LinearMap.toMatrix' (T r)).det = d) :
    Function.Surjective (Int.castRingHom E) := by
  intro r
  obtain ⟨H,hH,c⟩ := desc r
  obtain ⟨a,ha⟩ := centralizer_full B alt w v hw (T r) ρ full H hH c
  have he : T r = a • LinearMap.id := LinearMap.ext ha
  obtain ⟨t,ht⟩ := trace r
  obtain ⟨d,hd⟩ := degree r
  rw [he,map_smul,LinearMap.toMatrix'_id,Matrix.trace_smul] at ht
  rw [he,map_smul,LinearMap.toMatrix'_id,Matrix.det_smul] at hd
  obtain ⟨z,hz⟩ := integral_scalar_of_trace_degree a n hn t d
    (by simpa [mul_comm] using ht) (by simpa using hd)
  refine ⟨z,faithful ?_⟩
  change T (z : E) = T r
  rw [map_intCast,he,hz]
  ext x i
  simp

end Q473Plus
