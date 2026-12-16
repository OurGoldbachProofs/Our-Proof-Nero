import Q484.Geometry.UniversalKernel
import Q484.Geometry.KernelAction

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry
noncomputable section

variable {K : Type} [Field K] {n : ℕ}

private def kernelTestPoint (x : Fin n → K) : fieldSource K ⟶ kernelTest K n :=
  Over.homMk (Spec.map (CommRingCat.ofHom (MvPolynomial.eval x))) (by
    change Spec.map (CommRingCat.ofHom (MvPolynomial.eval x)) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (Fin n) K)) = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    ext k
    change MvPolynomial.eval x (MvPolynomial.C k) = k
    simp)

/-- Values at rational points separate sections of the universal affine space. -/
theorem kernelTest_section_ext [Infinite K] {s t : Γ((kernelTest K n).left, ⊤)}
    (h : ∀ g : fieldSource K ⟶ kernelTest K n, g.left.appTop s = g.left.appTop t) :
    s = t := by
  let e := Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) K))
  have hp : e.hom s = e.hom t := by
    apply MvPolynomial.funext
    intro x
    have hv (u : Γ((kernelTest K n).left, ⊤)) :
        (Scheme.ΓSpecIso (.of K)).hom ((kernelTestPoint x).left.appTop u) =
          MvPolynomial.eval x (e.hom u) :=
      ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (MvPolynomial.eval x))) u
    rw [← hv, ← hv, h (kernelTestPoint x)]
  exact (ConcreteCategory.congr_hom e.hom_inv_id s).symm.trans
    ((congrArg (fun u => e.inv u) hp).trans (ConcreteCategory.congr_hom e.hom_inv_id t))

namespace VectorExtension

variable {A : AbelianVariety K} (E F : VectorExtension A)
    (f g : E.total ⟶ F.total) [IsMonHom f] [IsMonHom g]
    (hf : f ≫ F.projection = E.projection) (hg : g ≫ F.projection = E.projection)

/-- Equality on field-valued kernels determines the natural map even on
nonreduced test schemes, by first comparing the universal polynomials. -/
theorem kernelMap_ext [Infinite K]
    (h : E.kernelMap F f hf (fieldSource K) = E.kernelMap F g hg (fieldSource K))
    (T : Over (Spec (.of K))) :
    E.kernelMap F f hf T = E.kernelMap F g hg T := by
  have hu : E.kernelMap F f hf (kernelTest K E.degree) (kernelVars K E.degree) =
      E.kernelMap F g hg (kernelTest K E.degree) (kernelVars K E.degree) := by
    funext i
    apply kernelTest_section_ext (K := K) (n := E.degree)
    intro p
    have hf' := E.kernelMap_natural F f hf p (kernelVars K E.degree)
    have hg' := E.kernelMap_natural F g hg p (kernelVars K E.degree)
    rw [h] at hf'
    exact congrFun (hf'.symm.trans hg') i
  apply AddMonoidHom.ext
  intro v
  obtain ⟨p, hp⟩ := exists_kernelTest_map T v
  have hf' := E.kernelMap_natural F f hf p (kernelVars K E.degree)
  have hg' := E.kernelMap_natural F g hg p (kernelVars K E.degree)
  rw [hu] at hf'
  rw [← funext hp]
  exact hf'.trans hg'.symm

end VectorExtension
end
end Q484.Geometry
