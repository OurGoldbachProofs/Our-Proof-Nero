import Q484.Mixed.ToricField
import Q484.Spread.Stage
import Q484.Spread.ArrowPairRebuild
import Q484.Readout.ImaginaryField

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Mixed
open Q484.Spread
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K]
  {B : AbelianVariety K} {V : VectorExtension B}
  {ρ : Type} [Fintype ρ]

/-- All finite data can be chosen on one layer. The chart equality includes
the full open domain, and the marked lift is recovered as a geometric point. -/
theorem exists_mixed_model {J : Type} [Fintype J] (a : J → Kˣ) (C : V.parameters ρ) (hg : V.goodParameters C)
    (x : V.points) (hd : B.cyclicDense (V.project (fieldSource K) x)) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra F K)
      (A : AbelianVariety F) (U : VectorExtension A)
      (M : Model A.variety B.variety) (P : Model U.total V.total)
      (hp : P.respectsAdd) (c : U.parameters ρ) (y : U.points) (b : J → Fˣ),
      (∀ i, algebraMap F K (b i : F) = (a i : K)) ∧
      IsMonHom M.overIso.hom ∧ IsMonHom P.overIso.hom ∧
      V.projection.left ≫ M.proj = P.proj ≫ U.projection.left ∧
      U.degree = V.degree ∧ (∃ i : F, i^2 = -1) ∧ U.goodParameters c ∧ vectorChart P hp c = C ∧
      P.extend hp y = x ∧
      DenseRange (fun n : ℤ => pointSupport A.variety
        (n • U.project (fieldSource F) y).toMul) := by
  obtain ⟨F, f, nf, alg, A, U, M, P, hm, hp, hk, hdg⟩ := exists_extension_model V
  have : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  obtain ⟨E, he, R, S, hs, hr', hs', hk', c, hc, eq⟩ :=
    chart_stage M P hm hp hk C hg
  have : NumberField E := NumberField.of_module_finite F E
  have : Algebra.IsAlgebraic E K := Algebra.IsAlgebraic.tower_top (K := F) E
  have : IsAlgClosure E K := ⟨inferInstance, inferInstance⟩
  obtain ⟨I, hI, hi⟩ := Q484.Readout.imaginaryField E K
  obtain ⟨J₀, hJ, hb⟩ := toricField E K a
  obtain ⟨D, hd', hID, T, W, hw, y, ht', hw', hk'', hy, hdy, hc', eq'⟩ :=
    marking_stage (U := baseChangeExtension E U) (V := V) R S hr' hs' hk' c hc x hd (I ⊔ J₀)
  obtain ⟨b,heq⟩ := hb D (le_trans le_sup_right hID)
  exact ⟨D, inferInstance, NumberField.of_module_finite E D, inferInstance,
    baseChangeAbelian D (baseChangeAbelian E A), baseChangeExtension D (baseChangeExtension E U),
    T, W, hw, changeChart D c, y, b, heq, ht', hw', hk'', hdg, hi D (le_trans le_sup_left hID), hc', eq'.trans eq, hy, hdy⟩

end Q484.Mixed

