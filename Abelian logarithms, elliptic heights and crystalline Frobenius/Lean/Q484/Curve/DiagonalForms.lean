import Q484.Curve.InvariantRows

namespace Q484.Curve
open Module
noncomputable section
variable {F K : Type*} [Field F] [Field K] [Algebra F K] {g : ℕ}

/-- In a separating parameter the diagonal coefficients determine every
pullback of an invariant differential. -/
def diagonalForms (u : K) (z : Fin g → K) :
    Module.Dual F (Fin g → F) →ₗ[F] Module.Dual K (Derivation F K K) where
  toFun ℓ :=
    { toFun := fun D => D u * ∑ i, ℓ (Pi.single i 1) • z i
      map_add' := by intro D E; simp [add_mul]
      map_smul' := by intro a D; simp [mul_assoc] }
  map_add' := by
    intro ℓ r
    ext D
    simp [add_smul,Finset.sum_add_distrib,mul_add]
  map_smul' := by
    intro a ℓ
    ext D
    simp [Algebra.smul_def,mul_assoc,← Finset.mul_sum]
    ring

theorem diagonalForms_proj (u : K) (z : Fin g → K) (δ : Derivation F K K)
    (hu : δ u = 1) (i : Fin g) :
    diagonalForms (F := F) u z (LinearMap.proj i) δ = z i := by
  change δ u * ∑ j, (Pi.single j (1 : F) : Fin g → F) i • z j = _
  simp [hu,Pi.single_apply,ite_smul]

theorem diagonalForms_injective (u : K) (z : Fin g → K) (δ : Derivation F K K)
    (hu : δ u = 1) (hz : LinearIndependent F z) :
    Function.Injective (diagonalForms (F := F) u z) := by
  apply (injective_iff_map_eq_zero _).2
  intro ℓ h
  have h0 := DFunLike.congr_fun h δ
  change δ u * ∑ i, ℓ (Pi.single i 1) • z i = 0 at h0
  rw [hu,one_mul] at h0
  have hℓ := Fintype.linearIndependent_iff.mp hz (fun i => ℓ (Pi.single i 1)) h0
  apply LinearMap.ext
  intro v
  have hv : v = ∑ i, v i • (Pi.single i (1 : F) : Fin g → F) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [hv,map_sum]
  simp [hℓ]

end
end Q484.Curve
