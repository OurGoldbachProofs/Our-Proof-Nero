import Q484.JointCrystal.CurveModelSection
import Q484.JointCrystal.CurveModelOrbit

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height Q484.Crystal Q484.Quant MvPolynomial
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  (Y D A : Over (Spec (.of F))) [GrpObj Y] [GrpObj D] [GrpObj A]
  [IsCommMonObj Y] [IsCommMonObj D] [IsCommMonObj A]

abbrev CurveSection (B : Over (Spec (.of F))) := Σ U : B.left.Opens, Γ(B.left, U)

abbrev CurveModelCoordinate := CurveSection Y ⊕ (Fin 2 × CurveSection D) ⊕ (Fin 2 × CurveSection A)

def curveModelValue
    {F K : Type} [Field F] [Field K] [Algebra F K]
  (Y D A : Over (Spec (.of F))) [GrpObj Y] [GrpObj D] [GrpObj A]
  [IsCommMonObj Y] [IsCommMonObj D] [IsCommMonObj A]
  (N : ℕ) [NeZero N] (P : (schemePoints Y (Over.mk (fieldSpecMap F K))))
  (i : CurveModelCoordinate Y D A)
    (y : CurveModelPoints N P ((schemePoints D (Over.mk (fieldSpecMap F K)))) ((schemePoints A (Over.mk (fieldSpecMap F K))))) : K :=
  Sum.elim (fun a : CurveSection Y => curveModelSection (B := Y) a.1 a.2 (curveModelMarked N P y.1))
    (Sum.elim (fun a : Fin 2 × CurveSection D => curveModelSection (B := D) a.2.1 a.2.2 (y.2.1 a.1).val)
      (fun a : Fin 2 × CurveSection A => curveModelSection (B := A) a.2.1 a.2.2 (y.2.2 a.1).val)) i

theorem curveModelValue_act
    {F K : Type} [Field F] [Field K] [Algebra F K]
  (Y D A : Over (Spec (.of F))) [GrpObj Y] [GrpObj D] [GrpObj A]
  [IsCommMonObj Y] [IsCommMonObj D] [IsCommMonObj A]
  (N : ℕ) [NeZero N] (P : (schemePoints Y (Over.mk (fieldSpecMap F K))))
  (fixed : ∀ g : K ≃ₐ[F] K, g • P = P)
  (g : K ≃ₐ[F] K) (i : CurveModelCoordinate Y D A)
    (y : CurveModelPoints N P ((schemePoints D (Over.mk (fieldSpecMap F K)))) ((schemePoints A (Over.mk (fieldSpecMap F K))))) :
    g (curveModelValue Y D A N P i y) =
      curveModelValue Y D A N P i (curveModelTranslate N P fixed g y) := by
  rcases i with a | (a | a)
  · change g (curveModelSection (B := Y) a.1 a.2 (curveModelMarked N P y.1)) =
      curveModelSection (B := Y) a.1 a.2 (curveModelMarked N P (markedTranslate N P fixed g y.1))
    rw [curveModelSection_act, curveModelMarked_act N P fixed]
  · exact curveModelSection_act a.2.1 a.2.2 g (y.2.1 a.1).val
  · exact curveModelSection_act a.2.1 a.2.2 g (y.2.2 a.1).val

theorem curveModelMatrix_orbit
    {F K : Type} [Field F] [Field K] [Algebra F K]
  (Y D A : Over (Spec (.of F))) [GrpObj Y] [GrpObj D] [GrpObj A]
  [IsCommMonObj Y] [IsCommMonObj D] [IsCommMonObj A]
  (N : ℕ) [NeZero N] (P : (schemePoints Y (Over.mk (fieldSpecMap F K))))
  (fixed : ∀ g : K ≃ₐ[F] K, g • P = P)
  [NumberField F] [NumberField K] [IsScalarTower ℚ F K]
  {I X J : Type} [LinearOrder I] (Q : (schemePoints Y (Over.mk (fieldSpecMap F K)))) (hQ : N • Q = P)
  (b : killedBy N ((schemePoints Y (Over.mk (fieldSpecMap F K)))) ≃+ TorsionCoords I N)
  (β₀ : killedBy N ((schemePoints D (Over.mk (fieldSpecMap F K)))) ≃+ (ZMod N × ZMod N))
  (β : killedBy N ((schemePoints A (Over.mk (fieldSpecMap F K)))) ≃+ (ZMod N × ZMod N))

  (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K)
    (num den : X → X → MvPolynomial J F)
    (a : J → CurveModelCoordinate Y D A) (x : J → Col I (PairIndex I) → ZMod N) :
    let C := curveModelDecode N P Q hQ b β₀ β
    let action := columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β)
    let Z := fun v : J → Col I (PairIndex I) → ZMod N =>
      curveModelLetters num den (fun i => curveModelValue Y D A N P (a i) (C (v i)))
    (Z x).map (orbitEmbedding τ g) = (Z (fun i => action g (x i))).map τ := by
  exact curveModelLetters_column N P Q hQ fixed b β₀ β τ g num den
    (fun i => curveModelValue Y D A N P (a i))
    (fun i => curveModelValue_act Y D A N P fixed g (a i)) x

end
end Q484.JointCrystal
