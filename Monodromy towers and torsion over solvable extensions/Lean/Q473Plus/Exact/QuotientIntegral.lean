import Q473Plus.Exact.QuotientLevels

noncomputable section
namespace Q473Plus.Exact
open Matrix Q473.PrimeBridge Q473.DepthBridge

variable {p : ℕ} [Fact p.Prime] {N X : Type*} [Fintype N] [DecidableEq N]

theorem transposeEvaluation {R D : Type*} [CommRing R] [AddCommGroup D] [Module R D]
    (A : Matrix N N R) (v : N → D) :
    (Module.piEquiv N R D v).comp (Matrix.toLin' Aᵀ) =
      Module.piEquiv N R D (fun i => ∑ j, A i j • v j) := by
  apply (Pi.basisFun R N).ext
  intro i
  rw [LinearMap.comp_apply, Matrix.toLin'_apply, Pi.basisFun_apply,
    Matrix.mulVec_single_one, Module.piEquiv_apply_apply, Module.piEquiv_apply_apply]
  simp [Pi.single_apply]

theorem integralFixed_iff {R D : Type*} [CommRing R] [AddCommGroup D] [Module R D]
    (A : Matrix N N R) (v : N → D) :
    (fun i => ∑ j, A i j • v j) = v ↔ ∀ y,
      Module.piEquiv N R D v (Matrix.toLin' Aᵀ y) = Module.piEquiv N R D v y := by
  rw [← (Module.piEquiv N R D).injective.eq_iff, ← transposeEvaluation]
  exact ⟨fun h y => DFunLike.congr_fun h y, fun h => LinearMap.ext h⟩

def integralTranspose (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p])) (h : ℕ)
    (z : Subgroup.derivedSeries H h) : (N → ℤ_[p]) →ₗ[ℤ_[p]] (N → ℤ_[p]) :=
  Matrix.toLin' z.val.val.valᵀ

def integralCoinvariants (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p])) (h : ℕ) :=
  differenceLattice (integralTranspose H h)

def integralMatrixQuotientEquiv (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p])) (n h : ℕ) :
    letI : Module ℤ_[p] (ZMod (p^n)) := Module.compHom _ (PadicInt.toZModPow n)
    matrixFixed H n h ≃+
      (((N → ℤ_[p]) ⧸ integralCoinvariants H h) →ₗ[ℤ_[p]] ZMod (p^n)) := by
  letI : Module ℤ_[p] (ZMod (p^n)) := Module.compHom _ (PadicInt.toZModPow n)
  exact fixedQuotientEquiv (integralTranspose H h)
    (Module.piEquiv N ℤ_[p] (ZMod (p^n))).toAddEquiv (matrixFixed H n h) (by
      intro v
      constructor
      · intro hv z
        exact (integralFixed_iff z.val.val.val v).mp (hv z.val z.property)
      · intro hv z hz
        exact (integralFixed_iff z.val.val v).mpr (hv ⟨z,hz⟩))

def integralPointQuotientEquiv [AddCommGroup X] (Γ : Type*) [Group Γ] [DistribMulAction Γ X]
    (E : LayerCoordinates p N X) (n : ℕ) (hn : 0 < n) (h : ℕ) :
    letI : Module ℤ_[p] (ZMod (p^n)) := Module.compHom _ (PadicInt.toZModPow n)
    pointFixed Γ X p n h ≃+
      (((N → ℤ_[p]) ⧸ integralCoinvariants (LayerCoordinates.representation Γ E).range h)
        →ₗ[ℤ_[p]] ZMod (p^n)) :=
  ((finiteLayerEquiv Γ E n hn).restrict h).trans (integralMatrixQuotientEquiv _ n h)

end Q473Plus.Exact
