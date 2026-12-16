import Q484.AddSection.Origin
import Q484.Main.ProjectiveCoordinates

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.AddSection
open Q484.Geometry Q484.AddGraph Q484.Local Q484.Projection.ProjectiveChart Q484.Main
noncomputable section

variable {K I L : Type} [Field K] [NormedField L] [Algebra K L] {A : AbelianVariety K}

/-- Normalized projective coordinates with a distinguished unit coordinate. -/
structure MaxChart (e : A.variety.left ⟶ space I K) (y : A.pointsOver L) where
  coord : I → L
  normed : Normalized (y.toMul.left ≫ e) coord
  idx : I
  unit : coord idx = 1

theorem MaxChart.mem {e : A.variety.left ⟶ space I K} {y : A.pointsOver L}
    (c : MaxChart e y) :
    y.toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K c.idx :=
  (c.normed.mem c.idx).mp (by rw [c.unit]; exact one_ne_zero)

def chosenChart [Fintype I] (e : A.variety.left ⟶ space I K) (y : A.pointsOver L) :
    MaxChart e y :=
  let h := normalized_exists (y.toMul.left ≫ e)
  ⟨h.choose, h.choose_spec, h.choose_spec.unit.choose, h.choose_spec.unit.choose_spec⟩

variable (E : VectorExtension A) (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)

def chartVector (a : E.ambientPoints L) (c : MaxChart e (E.project _ a)) :
    Fin E.degree → L :=
  vectorAt E a (sectionValueAt E e s c.idx (E.project _ a) c.mem)

theorem chartVector_zero (hs0 : ∀ i (u : fieldSource K ⟶ standardObject A e i),
    u ≫ standardMap A e i = 1 → u ≫ s i = 1)
    (c : MaxChart e (E.project _ (0 : E.ambientPoints L))) :
    chartVector E e s 0 c = 0 := by
  have h (y : A.pointsOver L) (hy : y = 0) (d : MaxChart e y) :
      vectorAt E 0 (sectionValueAt E e s d.idx y d.mem) = 0 := by
    subst y
    exact vectorAt_zero E e s hs0 d.idx d.mem
  exact h _ (map_zero (E.project _)) c

end
end Q484.AddSection
