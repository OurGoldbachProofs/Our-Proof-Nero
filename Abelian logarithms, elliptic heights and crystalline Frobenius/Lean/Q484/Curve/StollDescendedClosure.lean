import Q484.Curve.StollLogTwist
import Q484.Curve.StollModelLocalClosure
namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Module
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

variable {k F K : Type} [Field k] [CharZero k] [Field F] [CharZero F] [Algebra k F]
    [IsAlgClosure k F] [IsAlgClosed F] [Algebra.IsAlgebraic k F] [Algebra.IsAlgebraic ℚ F]
    [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra F K] [IsAlgClosed K]
    {n : ℕ}

variable (B : AbelianVariety k) (X : Over (Spec (.of k))) (g : X ⟶ B.variety)
local notation "AV" => modelBaseObject B F
local notation "ee" => modelBaseIso B F
local notation "cc" => ambientBase X F
local notation "ff" => stollCurvePoints (ambientBase X F) (modelBaseObject B F)
    (CategoryTheory.Functor.map (Over.pullback (fieldSpecMap k F)) g)

theorem stoll_descended_closure (main : allPlacesAbelianLogarithm)
    (U : B.variety.left.Opens)
    (h : pointSupport (AV).variety (AV).origin ∈ (pullback.fst B.variety.hom (fieldSpecMap k F)) ⁻¹ᵁ U)
    (s : Fin n → Γ(B.variety.left,U))
    (good : (AV).goodParameters (stollBaseChart B U h s))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hd : Dense {z : K | IsAlgebraic ℚ_[p] z})
    (L : (AV).points →+ (Fin n → K)) (hn : (AV).normalizedLog p (stollBaseChart B U h s) L)
    (fin : (commonZeros (modelInclusion AV B ee).range ff L K).Finite) :
    ∃ (Z : Over (Spec (.of k))) (i : Z ⟶ B.variety),
      IsClosedImmersion i.left ∧ AlgebraicGeometry.IsReduced Z.left ∧
      AlgebraicGeometry.IsFinite Z.hom ∧
      ∀ (q : ℕ) [Fact q.Prime] (T : Type) [NontriviallyNormedField T] [CharZero T]
        [CompleteSpace T] [IsAlgClosed T] [Algebra F T] [NormedAlgebra ℚ_[q] T],
        Dense {z : T | IsAlgebraic ℚ_[q] z} →
        ∀ (G : Type) [AddCommGroup G] [TopologicalSpace G] (j : (AV).points →+ G)
          (log : G →+ (Fin n → T)), Continuous log → (AV).normalizedLog q (stollBaseChart B U h s) (log.comp j) →
          ∀ a ∈ Set.range ff, j a ∈ closure (j '' ((modelInclusion AV B ee).range : Set (AV).points)) →
          ∃ y : Over.mk (fieldSpecMap k F) ⟶ Z, y ≫ i = (modelPointEquiv AV B ee a).toMul := by
  exact stoll_model_local_closure B X g main (stollBaseChart B U h s) good p hd L hn fin
    (stoll_log_twist B U h s p L hn)

end Q484.Curve
