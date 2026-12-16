import Q484.Rank.AbelianSubgroup
import Q484.Rank.PowerExistence
import Q484.Rank.FamilyLogs
import Q484.Geometry.ChartExistence

namespace Q484.Rank
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Matrix
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] schemePointZariski
variable {K J : Type} [Field K] [Fintype J]

structure FamilyGeometry (A : AbelianVariety K) (x : J → A.points) where
  P : AbelianVariety K
  π : J → (P.variety ⟶ A.variety)
  [hπ : ∀ j, IsMonHom (π j)]
  limit : IsLimit (Fan.mk (f := fun _ : J => A.variety) P.variety π)
  point : P.points
  proj : ∀ j, point.toMul ≫ π j = (x j).toMul
  B : AbelianVariety K
  f : B.variety ⟶ P.variety
  [hom : IsMonHom f]
  [closed : IsClosedImmersion f.left]
  image : (B.trivialExtension.pointMap P.trivialExtension f).range =
    componentIn (pointClosure (AddSubgroup.zmultiples point)
      (pointTranslation_continuous P.variety) (pointNegation_continuous P.variety))
      (pointTranslation_continuous P.variety) (pointNegation_continuous P.variety)
  d : ℕ
  C : B.parameters (Fin d)
  good : B.goodParameters C

attribute [instance] FamilyGeometry.hπ FamilyGeometry.hom FamilyGeometry.closed

theorem family_geometry [IsAlgClosed K] (A : AbelianVariety K) (x : J → A.points) :
    Nonempty (FamilyGeometry A x) := by
  obtain ⟨P,π,hπ,⟨h⟩⟩ := existsAbelianPower A J
  let z : P.points := Additive.ofMul (Fan.IsLimit.lift h (fun i => (x i).toMul))
  obtain ⟨B,f,hf,hc,hi⟩ := cyclic_component P z
  obtain ⟨d,C,hC⟩ := B.exists_goodParameters
  exact ⟨{ P := P, π := π, hπ := hπ, limit := h, point := z,
           proj := fun j => Fan.IsLimit.fac h (fun i => (x i).toMul) j,
           B := B, f := f, hom := hf, closed := hc, image := hi, d := d, C := C, good := hC }⟩

namespace FamilyGeometry
variable {A : AbelianVariety K} {x : J → A.points} (F : FamilyGeometry A x) {n : ℕ}

def columns (D : A.parameters (Fin n)) (s : Fin F.d) (ij : Fin n × J) :=
  F.B.trivialExtension.coordinateMatrix F.C (F.B.trivial_goodParameters F.C F.good)
    (D.pull (F.f ≫ F.π ij.2) (MonObj.one_comp (X := fieldSource K) (F.f ≫ F.π ij.2))) ij.1 s

theorem generic [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (main : allPlacesAbelianLogarithm) (p : ℕ) [Fact p.Prime]
    {L : Type} [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L]
    [Algebra K L] [NormedAlgebra ℚ_[p] L] (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (D : A.parameters (Fin n)) (hg : A.goodParameters D)
    (log : A.points →+ (Fin n → L)) (hl : A.normalizedLog p D log) :
    ∃ u : Fin F.d → L, AlgebraicIndependent K u ∧
      ∀ i j, log (x j) i = ∑ s, algebraMap K L (F.columns D s (i,j)) * u s := by
  obtain ⟨a,y,ha,hf,hy⟩ := component_variety_dense F.P F.B F.f F.point F.image
  refine family_logs main p hd F.B A (fun j => F.f ≫ F.π j) F.C F.good D hg log hl x y hy a ha ?_
  intro j
  let q := F.P.trivialExtension.pointMap A.trivialExtension (F.π j)
  have he : q F.point = x j := congrArg Additive.ofMul (F.proj j)
  rw [← he, ← map_nsmul, ← hf]
  exact congrArg Additive.ofMul (Category.assoc y.toMul F.f (F.π j)).symm

end FamilyGeometry
end
end Q484.Rank



