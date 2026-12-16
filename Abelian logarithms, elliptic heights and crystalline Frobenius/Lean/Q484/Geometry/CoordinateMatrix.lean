import Q484.Geometry.UniversalStatement

namespace Q484.Geometry.VectorExtension

noncomputable section

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    {d b : ℕ} (C : E.parameters (Fin d)) (good : E.goodParameters C)

def coordinateVector (j : Fin d) : lieSpace E.total E.origin :=
  (good.2.2 (Pi.single j 1)).choose

theorem coordinateVector_spec (j : Fin d) :
    (fun i => Lie.eval E.total E.origin (E.coordinateVector C good j) (C.germ i)) =
      Pi.single j 1 :=
  (good.2.2 (Pi.single j 1)).choose_spec

variable (B : E.parameters (Fin b))

/-- Each column evaluates the differentials of B on a dual vector of C. -/
def coordinateMatrix : Matrix (Fin b) (Fin d) K :=
  fun i j => Lie.eval E.total E.origin (E.coordinateVector C good j) (B.germ i)

variable {L : Type} [NontriviallyNormedField L] [Algebra K L]

theorem fderiv_coordinateMatrix
    (g : (Fin d → L) → Fin b → L)
    (hv : ∀ v : lieSpace E.total E.origin,
      fderiv L g 0 (fun j => algebraMap K L (Lie.eval E.total E.origin v (C.germ j))) =
        fun i => algebraMap K L (Lie.eval E.total E.origin v (B.germ i))) :
    (fderiv L g 0).toLinearMap =
      Matrix.toLin' ((E.coordinateMatrix C good B).map (algebraMap K L)) := by
  apply LinearMap.toMatrix'.injective
  rw [LinearMap.toMatrix'_toLin']
  ext i j
  have hj : (fun k => algebraMap K L
      (Lie.eval E.total E.origin (E.coordinateVector C good j) (C.germ k))) =
      Pi.single j (1 : L) := by
    funext k
    rw [congrFun (E.coordinateVector_spec C good j) k]
    by_cases hk : k = j <;> simp [Pi.single_apply, hk]
  have he := hv (E.coordinateVector C good j)
  rw [hj] at he
  exact congrFun he i

/-- The finite product coordinates give continuity without completeness. -/
def coordinateCLM : (Fin d → L) →L[L] (Fin b → L) where
  toLinearMap := Matrix.toLin' ((E.coordinateMatrix C good B).map (algebraMap K L))
  cont := by
    apply continuous_pi
    intro i
    change Continuous (fun x : Fin d → L =>
      ∑ j, algebraMap K L (E.coordinateMatrix C good B i j) * x j)
    exact continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))

theorem hasFDerivAt_coordinateCLM
    (g : (Fin d → L) → Fin b → L) (hg : DifferentiableAt L g 0)
    (hv : ∀ v : lieSpace E.total E.origin,
      fderiv L g 0 (fun j => algebraMap K L (Lie.eval E.total E.origin v (C.germ j))) =
        fun i => algebraMap K L (Lie.eval E.total E.origin v (B.germ i))) :
    HasFDerivAt g (E.coordinateCLM C good B) 0 := by
  have he : fderiv L g 0 = E.coordinateCLM C good B :=
    ContinuousLinearMap.coe_injective (E.fderiv_coordinateMatrix C good B g hv)
  rw [← he]
  exact hg.hasFDerivAt

theorem hasFDerivAt_coordinateMatrix [CompleteSpace L]
    (g : (Fin d → L) → Fin b → L) (hg : DifferentiableAt L g 0)
    (hv : ∀ v : lieSpace E.total E.origin,
      fderiv L g 0 (fun j => algebraMap K L (Lie.eval E.total E.origin v (C.germ j))) =
        fun i => algebraMap K L (Lie.eval E.total E.origin v (B.germ i))) :
    HasFDerivAt g (LinearMap.toContinuousLinearMap
      (Matrix.toLin' ((E.coordinateMatrix C good B).map (algebraMap K L)))) 0 := by
  rw [← E.fderiv_coordinateMatrix C good B g hv]
  exact hg.hasFDerivAt

end
end Q484.Geometry.VectorExtension
