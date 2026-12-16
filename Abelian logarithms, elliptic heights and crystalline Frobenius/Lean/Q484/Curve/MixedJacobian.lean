import Q484.Geometry.Trivial
import Q484.Curve.MixedLie
import Q484.Curve.EtaleDifferential
import Q484.Geometry.CoordinateMatrix
import Q484.Geometry.PullChart
import Q484.Spread.ChartStalk

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local
open Q484.Spread Q484.TangentBase Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section

variable {F I : Type} [Field F]
set_option maxHeartbeats 1600000 in
theorem factorGermEval (A B : AbelianVariety F) (π : A.variety ⟶ B.variety)
    [IsMonHom π] {d : ℕ} (C : B.parameters (Fin d))
    (v : lieSpace A.variety A.origin) (l : Fin d) :
    Lie.eval B.variety B.origin (factorDifferential B A π v) (C.germ l) =
    Lie.eval A.variety A.origin v ((C.pull π (MonObj.one_comp (X := fieldSource F) π)).germ l) := by
  have hp := MonObj.one_comp (X := fieldSource F) π
  have heq := (TraceTangent.projected_exists B.variety A.variety B.origin A.origin π hp v).choose_spec.trans
    (tangentPoint_proj (X := B.variety) (Y := A.variety) (e := B.origin) (d := A.origin)
      π.left (TraceTangent.tangentProjection_origin _ _ _ _ π hp) v)
  have he := Spec.map_injective
    ((cancel_mono (B.variety.left.fromSpecStalk (pointSupport B.variety B.origin))).mp heq)
  have hv := congrArg (fun f : Lie.localRing B.variety B.origin ⟶ CommRingCat.of (DualNumber F) =>
    (f (C.germ l)).snd) he
  change Lie.eval B.variety B.origin (factorDifferential B A π v) (C.germ l) =
    Lie.eval A.variety A.origin v (localPull (X := B.variety) (Y := A.variety)
      (e := B.origin) (d := A.origin) π.left (TraceTangent.tangentProjection_origin _ _ _ _ π hp)
        (C.germ l)) at hv
  rw [localPull_germ C] at hv
  exact hv

set_option maxHeartbeats 2400000 in
theorem mixedJacobian [CharZero F] [IsAlgClosed F]
    (A₀ : AbelianVariety F) (A : I → AbelianVariety F) (d e : I → ℕ)
    {g : ℕ} (C₀ : A₀.parameters (Fin g)) (good₀ : A₀.goodParameters C₀)
    (C : ∀ i, (A i).parameters (Fin (d i))) (good : ∀ i, (A i).goodParameters (C i))
    (π : ∀ i, Fin (e i) → (A₀.variety ⟶ (A i).variety)) [∀ i b, IsMonHom (π i b)]
    (P : AbelianVariety F) (ρ : ∀ j : Σ i, Fin (e i), P.variety ⟶ (A j.1).variety)
    [∀ j, IsMonHom (ρ j)]
    (h : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (A j.1).variety) P.variety ρ))
    (f : A₀.variety ⟶ P.variety) [IsMonHom f] [IsFinite f.left] [Surjective f.left] [Etale f.left]
    (fac : ∀ i b, f ≫ ρ ⟨i,b⟩ = π i b) :
    ∃ J : (Fin g → F) ≃ₗ[F] (∀ i, Fin (e i) → Fin (d i) → F),
      ∀ k i b l, J (Pi.single k 1) i b l =
      (A₀.trivialExtension.coordinateMatrix C₀
        (A₀.trivial_goodParameters C₀ good₀) ((C i).pull (π i b)
          (MonObj.one_comp (X := fieldSource F) (π i b)))) l k := by
  let E := lieParameterEquiv A₀ C₀ good₀
  let D := LinearEquiv.ofBijective (factorDifferential P A₀ f) (etale_differential_bijective A₀ P f)
  let T := mixedLieEquiv A e P ρ h
  refine ⟨E.symm.trans (D.trans (T.trans (LinearEquiv.piCongrRight fun i =>
    LinearEquiv.piCongrRight fun _ : Fin (e i) => lieParameterEquiv (A i) (C i) (good i)))), ?_⟩
  intro k i b l
  let v := A₀.trivialExtension.coordinateVector C₀ (A₀.trivial_goodParameters C₀ good₀) k
  have hv : E.symm (Pi.single k 1) = v := by
    apply E.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (A₀.trivialExtension.coordinateVector_spec C₀ (A₀.trivial_goodParameters C₀ good₀) k).symm
  change Lie.eval (A i).variety (A i).origin
    (mixedLieEquiv A e P ρ h (factorDifferential P A₀ f (E.symm (Pi.single k 1))) i b)
    ((C i).germ l) = _
  rw [hv, mixedLieEquiv_comp A e P ρ h A₀ f i b (π i b) (fac i b)]
  exact factorGermEval A₀ (A i) (π i b) (C i) v l

end
end Q484.Curve

