import Q473Plus.Cad.AffineTower

namespace Q473Plus.Cad

variable {G Y : Type*} [Group G] {T : Subgroup G}

@[instance_reducible] def fiberAction (e : Y ≃ G ⧸ T) : MulAction G Y where
  smul g y := e.symm (g • e y)
  one_smul y := by
    change e.symm ((1 : G) • e y) = y
    rw [one_smul, e.symm_apply_apply]
  mul_smul g h y := by
    change e.symm ((g * h) • e y) = e.symm (g • e (e.symm (h • e y)))
    rw [e.apply_symm_apply, mul_smul]

theorem fiber_stabilizer (e : Y ≃ G ⧸ T) (g : G) :
    letI := fiberAction e
    g ∈ T ↔ g • e.symm (QuotientGroup.mk 1) = e.symm (QuotientGroup.mk 1) := by
  change g ∈ T ↔ e.symm (g • e (e.symm (QuotientGroup.mk 1))) = _
  rw [e.apply_symm_apply, e.symm.injective.eq_iff, eq_comm]
  change g ∈ T ↔ (QuotientGroup.mk 1 : G ⧸ T) = QuotientGroup.mk (g * 1)
  rw [QuotientGroup.eq]
  simp

theorem fiber_monodromy {K k B : Type*} [Field K] [Field k] [Algebra K k]
    [CommRing B] [Algebra K B]
    (σ : (k ≃ₐ[K] k) →* G) (e : (B →ₐ[K] k) ≃ G ⧸ T)
    (equivariance : ∀ ω : k ≃ₐ[K] k, ∀ z, e (ω.toAlgHom.comp z) = σ ω • e z)
    (ω : k ≃ₐ[K] k) (z : B →ₐ[K] k) (b : B) :
    letI := fiberAction e
    ω (z b) = (σ ω • z) b := by
  change (ω.toAlgHom.comp z) b = (e.symm (σ ω • e z)) b
  rw [← equivariance, e.symm_apply_apply]

end Q473Plus.Cad
