import Q484.Geometry.BasePoints
import Q484.Spread.ChartStalk

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Spread
namespace Q484.TangentBase
noncomputable section

variable {K : Type} [Field K] (L : Type) [Field L] [Algebra K L]
  {A : Over (Spec (.of K))} (e : fieldSource K ⟶ A)

abbrev baseProj (A : Over (Spec (.of K))) (L : Type) [Field L] [Algebra K L] :
    (ambientBase A L).left ⟶ A.left := pullback.fst A.hom (fieldSpecMap K L)

abbrev baseOrigin : fieldSource L ⟶ ambientBase A L :=
  ambientBasePoint (fieldPointArrow K L ≫ e)

theorem baseOrigin_proj :
    (baseOrigin L e).left ≫ baseProj A L = fieldSpecMap K L ≫ e.left :=
  ambientBasePoint_fst (fieldPointArrow K L ≫ e)

abbrev baseLocal : Lie.localRing A e →+* Lie.localRing (ambientBase A L) (baseOrigin L e) :=
  localPull (baseProj A L) (baseOrigin_proj L e)

variable {e} {ρ : Type} [Fintype ρ] (C : RegularChart A e ρ)

abbrev baseChart : RegularChart (ambientBase A L) (baseOrigin L e) ρ :=
  pullChart C (baseProj A L) (baseOrigin_proj L e)

theorem baseChart_germ (i : ρ) :
    baseLocal L e (C.germ i) = (baseChart L C).germ i :=
  localPull_germ C (baseProj A L) (baseOrigin_proj L e) i

theorem baseChart_mem (x : Over.mk (fieldSpecMap K L) ⟶ A) :
    pointSupport (ambientBase A L) (ambientBasePoint x) ∈ (baseChart L C).U ↔
      x.left (⊥ : PrimeSpectrum L) ∈ C.U := by
  change ((ambientBasePoint x).left ≫ pullback.fst A.hom (fieldSpecMap K L))
    (⊥ : PrimeSpectrum L) ∈ C.U ↔ _
  rw [ambientBasePoint_fst]

theorem baseChart_memK (x : fieldSource K ⟶ A) :
    pointSupport (ambientBase A L) (baseOrigin L x) ∈ (baseChart L C).U ↔
      pointSupport A x ∈ C.U := by
  change baseProj A L (pointSupport (ambientBase A L) (baseOrigin L x)) ∈ C.U ↔ _
  rw [support_pull (baseProj A L) x (baseOrigin L x) (baseOrigin_proj L x)]

theorem baseChart_evalK (x : fieldSource K ⟶ A) (hx : pointSupport A x ∈ C.U)
    (hy : pointSupport (ambientBase A L) (baseOrigin L x) ∈ (baseChart L C).U)
    (i : ρ) :
    (baseChart L C).evalK (baseOrigin L x) hy i = algebraMap K L (C.evalK x hx i) :=
  evalK_pull C (baseProj A L) (baseOrigin_proj L e) x (baseOrigin L x)
    (baseOrigin_proj L x) hx hy i

theorem baseChart_eval (x : Over.mk (fieldSpecMap K L) ⟶ A)
    (hx : x.left (⊥ : PrimeSpectrum L) ∈ C.U)
    (hy : pointSupport (ambientBase A L) (ambientBasePoint x) ∈ (baseChart L C).U)
    (i : ρ) :
    (baseChart L C).evalK (ambientBasePoint x) hy i = C.eval x hx i := by
  refine (sectionValue_pull (baseProj A L) C.U (C.coord i) (ambientBasePoint x).left hy).trans ?_
  have aux (z : Spec (.of L) ⟶ A.left) (hz : z = x.left)
      (hm : z (⊥ : PrimeSpectrum L) ∈ C.U) :
      sectionValue C.U (C.coord i) z hm = C.eval x hx i := by
    subst z
    rfl
  exact aux _ (ambientBasePoint_fst x) hy

end
end Q484.TangentBase
