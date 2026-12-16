import Q484.Geometry.Galois
import Q484.Geometry.TorsorLocal

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.JointCrystal
open Q484.Geometry

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
    {G A : Over (Spec (.of K))} [GrpObj G] [GrpObj A]

theorem curve_local_onto (p : G ⟶ A) [IsMonHom p]
    (sections : ∀ a : A.left, ∃ V : A.left.Opens, a ∈ V ∧ ∃
      (s : openSource A V ⟶ G), s ≫ p = openArrow A V) :
    Function.Surjective (mapFieldPoints (L := L) p) := by
  intro x
  obtain ⟨V,hV,s,hs⟩ := sections (x.toMul.left (⊥ : PrimeSpectrum L))
  refine ⟨Additive.ofMul (liftOpenPoint V x.toMul hV ≫ s), ?_⟩
  change Additive.ofMul ((liftOpenPoint V x.toMul hV ≫ s) ≫ p) = Additive.ofMul x.toMul
  rw [Category.assoc, hs, liftOpenPoint_fac]

end Q484.JointCrystal
