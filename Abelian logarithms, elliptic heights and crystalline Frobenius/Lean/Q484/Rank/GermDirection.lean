import Q484.Rank.ParamTangentSpan
import Q484.Rank.GermDifferential
import Q484.Rank.ParameterPull
import Q484.Rank.RationalDirections

namespace Q484.Rank
open Q484.Geometry Filter Topology
open scoped CategoryTheory.MonObj
noncomputable section

variable (p : ℕ) [Fact p.Prime] (A : AbelianVariety ℚ) {ρ : Type} [Fintype ρ]
    (D : A.parameters ρ) (hD : A.goodParameters D)
    (g : Lie.localRing A.variety A.origin →+* Germ (𝓝 (0 : ρ → ℚ_[p])) ℚ_[p])
    (f : Lie.localRing A.variety A.origin → (ρ → ℚ_[p]) → ℚ_[p])
    (hrep : ∀ a, (↑(f a) : Germ (𝓝 (0 : ρ → ℚ_[p])) ℚ_[p]) = g a)
    (hz : ∀ a, f a 0 = algebraMap ℚ ℚ_[p] (Lie.augmentation A.variety A.origin a))
    (hd : ∀ a, DifferentiableAt ℚ_[p] (f a) 0)
    (hpar : HasFDerivAt (fun v i => f (D.germ i) v)
      (ContinuousLinearMap.id ℚ_[p] (ρ → ℚ_[p])) 0)

attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm

include hrep hz hd hpar hD in
theorem germDirection (v : lieSpace A.variety A.origin) (a : Lie.localRing A.variety A.origin) :
    fderiv ℚ_[p] (f a) 0 (fun i => algebraMap ℚ ℚ_[p] (Lie.eval A.variety A.origin v (D.germ i))) =
      algebraMap ℚ ℚ_[p] (Lie.eval A.variety A.origin v a) := by
  let w := fun i => algebraMap ℚ ℚ_[p] (Lie.eval A.variety A.origin v (D.germ i))
  refine congrFun (paramTangent_ext A D hD (fun b => fderiv ℚ_[p] (f b) 0 w)
    (fun b => algebraMap ℚ ℚ_[p] (Lie.eval A.variety A.origin v b))
    (germ_fderiv_add p g f hrep hd w)
    (germ_fderiv_mul p (Lie.augmentation A.variety A.origin) g f hrep hz hd w) ?_ ?_ ?_) a
  · intro b c
    change algebraMap ℚ ℚ_[p] ((show Derivation ℚ _ ℚ from v) (b + c)) = _
    rw [map_add, map_add]
    rfl
  · intro b c
    have he : Lie.eval A.variety A.origin v (b*c) =
        Lie.augmentation A.variety A.origin b * Lie.eval A.variety A.origin v c +
        Lie.augmentation A.variety A.origin c * Lie.eval A.variety A.origin v b :=
      (show Derivation ℚ (Lie.localRing A.variety A.origin) ℚ from v).leibniz b c
    rw [he, map_add, map_mul, map_mul]
  · intro i
    let q : (ρ → ℚ_[p]) →L[ℚ_[p]] ℚ_[p] := ContinuousLinearMap.proj i
    have hi := (q.hasFDerivAt.comp 0 hpar).fderiv
    exact congrArg (fun L : (ρ → ℚ_[p]) →L[ℚ_[p]] ℚ_[p] => L w) hi

include hrep hz hd hpar hD in
theorem germPullDifferential [DecidableEq ρ] (K : Type) [Field K] [CharZero K] (s : endRing A K) :
    HasFDerivAt (fun v i => f ((parameterPull A K D s).germ i) v)
      (LinearMap.toContinuousLinearMap (Matrix.toLin'
        ((LinearMap.toMatrix' (coordinateTangent A K D hD s)).map (algebraMap ℚ ℚ_[p])))) 0 := by
  let F := fun v i => f ((parameterPull A K D s).germ i) v
  have hdF : DifferentiableAt ℚ_[p] F 0 := differentiableAt_pi.mpr (fun i => hd _)
  suffices fderiv ℚ_[p] F 0 = LinearMap.toContinuousLinearMap (Matrix.toLin'
        ((LinearMap.toMatrix' (coordinateTangent A K D hD s)).map (algebraMap ℚ ℚ_[p]))) by
    rw [← this]
    exact hdF.hasFDerivAt
  apply rationalDirections p
  intro x
  obtain ⟨v, rfl⟩ := hD.2.2 x
  funext i
  let q : (ρ → ℚ_[p]) →L[ℚ_[p]] ℚ_[p] := ContinuousLinearMap.proj i
  have hi := (q.hasFDerivAt.comp 0 hdF.hasFDerivAt).fderiv
  have eq := germDirection p A D hD g f hrep hz hd hpar v ((parameterPull A K D s).germ i)
  rw [parameterPull_eval A K D s hD v i] at eq
  exact (congrArg (fun L : (ρ → ℚ_[p]) →L[ℚ_[p]] ℚ_[p] =>
    L (fun j => algebraMap ℚ ℚ_[p] (Lie.eval A.variety A.origin v (D.germ j)))) hi).symm.trans eq

end
end Q484.Rank

