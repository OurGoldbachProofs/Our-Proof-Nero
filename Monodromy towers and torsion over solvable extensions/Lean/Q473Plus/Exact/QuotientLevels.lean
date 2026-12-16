import Q473Plus.Exact.Quotient
import Q473Plus.Exact.TateLevels

noncomputable section
namespace Q473Plus.Exact
open Matrix Q473.PrimeBridge Q473.DepthBridge

variable {p : ℕ} [Fact p.Prime] {N X : Type*} [Fintype N] [DecidableEq N]

theorem transposeFixed_iff {R : Type*} [CommRing R] (A : Matrix N N R) (v : N → R) :
    A.mulVec v = v ↔ ∀ y, dotProduct v (Aᵀ.mulVec y) = dotProduct v y := by
  constructor
  · intro h y
    rw [dotProduct_transpose_mulVec, h, dotProduct_comm]
  · intro h
    apply (dotProductEquiv R N).injective
    apply LinearMap.ext
    intro y
    change dotProduct (A.mulVec v) y = dotProduct v y
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec]
    exact h y

/-- Transposing all elements gives the same family as inverse-transpose
since inversion permutes the subgroup. -/
def transposeLayer (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p])) (n h : ℕ)
    (z : Subgroup.derivedSeries H h) :
    (N → ZMod (p^n)) →ₗ[ZMod (p^n)] (N → ZMod (p^n)) :=
  Matrix.toLin' (z.val.val.val.map (PadicInt.toZModPow n))ᵀ

def matrixQuotientEquiv (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p])) (n h : ℕ) :
    matrixFixed H n h ≃+
      Module.Dual (ZMod (p^n)) ((N → ZMod (p^n)) ⧸ differenceLattice (transposeLayer H n h)) :=
  fixedQuotientEquiv (transposeLayer H n h) (dotProductEquiv (ZMod (p^n)) N).toAddEquiv
    (matrixFixed H n h) (by
      intro v
      constructor
      · intro hv z
        exact (transposeFixed_iff _ v).mp (hv z.val z.property)
      · intro hv z hz
        exact (transposeFixed_iff _ v).mpr (hv ⟨z,hz⟩))

def pointQuotientEquiv [AddCommGroup X] (Γ : Type*) [Group Γ] [DistribMulAction Γ X]
    (E : LayerCoordinates p N X) (n : ℕ) (hn : 0 < n) (h : ℕ) :
    pointFixed Γ X p n h ≃+ Module.Dual (ZMod (p^n))
      ((N → ZMod (p^n)) ⧸ differenceLattice
        (transposeLayer (LayerCoordinates.representation Γ E).range n h)) :=
  ((finiteLayerEquiv Γ E n hn).restrict h).trans (matrixQuotientEquiv _ n h)

end Q473Plus.Exact
