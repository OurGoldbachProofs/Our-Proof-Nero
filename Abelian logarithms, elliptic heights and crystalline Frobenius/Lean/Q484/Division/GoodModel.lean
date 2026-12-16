import Q484.Geometry.Abelian
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Q484.Division
open Q484.Geometry

variable {K : Type} [Field K] [NumberField K]

/-- A good model on an open subscheme of Spec O_K with its generic fiber
identified as a group scheme. Geometric fibers are tested on algebraically
closed fields. -/
structure GoodModel (A : AbelianVariety K) (U : (Spec (.of (𝓞 K))).Opens) where
  generic : Spec (.of K) ⟶ U
  overBase : generic ≫ U.ι = Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))
  model : Over (U : Scheme)
  [group : GrpObj model]
  [comm : IsCommMonObj model]
  [smooth : Smooth model.hom]
  [proper : IsProper model.hom]
  connected : ∀ (k : Type) [Field k] [IsAlgClosed k] (p : Spec (.of k) ⟶ U),
    ConnectedSpace ↥(pullback model.hom p : Scheme)
  comparison : A.variety ≅ (Over.pullback generic).obj model
  [hom : IsMonHom comparison.hom]

/-- Milne, Abelian Varieties (1986), Remark 20.9, over the ring of integers. -/
def milneGoodModel (A : AbelianVariety K) : Prop :=
  ∃ U : (Spec (.of (𝓞 K))).Opens, Nonempty (GoodModel A U)

abbrev basePrimes (U : (Spec (.of (𝓞 K))).Opens) : TopologicalSpace.Opens (PrimeSpectrum (𝓞 K)) := U

theorem goodModel_open_nonempty {A : AbelianVariety K}
    {U : (Spec (.of (𝓞 K))).Opens} (M : GoodModel A U) :
    (basePrimes U : Set (PrimeSpectrum (𝓞 K))).Nonempty := by
  let x := M.generic (⊥ : PrimeSpectrum K)
  exact ⟨x.val, x.property⟩

end Q484.Division


