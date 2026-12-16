import Q484.Curve.StollModelCurve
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

theorem stoll_model_local_closure (main : allPlacesAbelianLogarithm)
    (chart : (AV).parameters (Fin n)) (good : (AV).goodParameters chart)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hd : Dense {z : K | IsAlgebraic ℚ_[p] z})
    (L : (AV).points →+ (Fin n → K)) (hn : (AV).normalizedLog p chart L)
    (fin : (commonZeros (modelInclusion AV B ee).range ff L K).Finite)
    (twist : letI := modelAction AV B ee
             ∀ σ : F ≃ₐ[k] F, ∃ (_ : Algebra F K) (N : (AV).points →+ (Fin n → K))
               (T : (Fin n → K) →ₗ[K] (Fin n → K)),
               (AV).normalizedLog p chart N ∧ ∀ a, L (σ • a) = T (N a)) :
    ∃ (Z : Over (Spec (.of k))) (i : Z ⟶ B.variety),
      IsClosedImmersion i.left ∧ AlgebraicGeometry.IsReduced Z.left ∧
      AlgebraicGeometry.IsFinite Z.hom ∧
      ∀ (q : ℕ) [Fact q.Prime] (T : Type) [NontriviallyNormedField T] [CharZero T]
        [CompleteSpace T] [IsAlgClosed T] [Algebra F T] [NormedAlgebra ℚ_[q] T],
        Dense {z : T | IsAlgebraic ℚ_[q] z} →
        ∀ (G : Type) [AddCommGroup G] [TopologicalSpace G] (j : (AV).points →+ G)
          (log : G →+ (Fin n → T)), Continuous log → (AV).normalizedLog q chart (log.comp j) →
          ∀ a ∈ Set.range ff, j a ∈ closure (j '' ((modelInclusion AV B ee).range : Set (AV).points)) →
          ∃ y : Over.mk (fieldSpecMap k F) ⟶ Z, y ≫ i = (modelPointEquiv AV B ee a).toMul := by
  obtain ⟨Z,i,cl,red,finite,points⟩ := stoll_model_curve_subscheme B X g main chart good p hd L hn fin twist
  let Γ := (modelInclusion AV B ee).range
  obtain ⟨_,_,_,_,_,_,_,_,_,all⟩ := stoll_normalized_family main chart good Γ p hd L hn
  refine ⟨Z,i,cl,red,finite,?_⟩
  intro q _ T _ _ _ _ _ _ hT G _ _ j log cont normal a ha hc
  apply (points _).mp
  rw [(all q T hT _ normal).2.1 _ ff]
  obtain ⟨x,hx,eq⟩ := stoll_image_closure (K := T) Γ ff j log cont (show a ∈ _ from ⟨ha,hc⟩)
  exact ⟨x,hx,congrArg (modelPointEquiv AV B ee) eq⟩

end Q484.Curve
