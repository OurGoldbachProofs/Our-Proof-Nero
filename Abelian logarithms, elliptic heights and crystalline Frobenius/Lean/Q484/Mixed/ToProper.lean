import Q484.Mixed.Specialize
import Q484.Mixed.ScaleWitness
import Q484.Mixed.Axis

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Q484.Geometry

variable {K : Type} [Field K] (A : AbelianVariety K)
  (T : Type) [Fintype T]

/-- A homomorphism from a split torus to an abelian variety vanishes.
We evaluate the same morphism at the ground field and at a Laurent
series field. Properness provides a specialization at the origin. -/
theorem torus_to_proper
    (g : schemeTorus K T ⟶ A.variety)
    (f : Additive (T → Kˣ) →+ testGroup A K)
    (h : ∀ x, (f x).toMul = schemeTorusPoints K K T x.toMul ≫ g)
    (fF : Additive (T → (FractionRing (PowerSeries K))ˣ) →+
      testGroup A (FractionRing (PowerSeries K)))
    (hF : ∀ x, (fF x).toMul =
      schemeTorusPoints K (FractionRing (PowerSeries K)) T x.toMul ≫ g) :
    f = 0 := by
  classical
  apply torusAxis_zero
  intro i a
  let F := FractionRing (PowerSeries K)
  obtain ⟨ev, z, hs, hd, hz⟩ := scaleWitness a
  have natural {D : Type} [CommRing D] [Algebra K D]
      (φ : D →ₐ[K] F) (x : Dˣ) (p : testGroup A D)
      (hp : p.toMul = schemeTorusPoints K D T (torusAxis i x) ≫ g) :
      pull A φ p = fF (Additive.ofMul (torusAxis i (Units.map φ.toMonoidHom x))) := by
    apply Additive.toMul.injective
    change algebraSpecPoint K D F φ ≫ p.toMul = _
    rw [hp, ← Category.assoc, schemeTorusPoints_natural, torusAxis_natural, hF]
    rfl
  let p := fF (Additive.ofMul (torusAxis i z))
  refine no_translation A (scaleSeries a) (scaleFraction a) ev hs hd p _ ?_
  have e := natural (scaleFraction a) z p (hF _)
  rw [e, hz, torusAxis_mul]
  exact (map_add fF (Additive.ofMul (torusAxis i z))
    (Additive.ofMul (torusAxis i (Units.map (Algebra.ofId K F).toMonoidHom a)))).trans
    (congrArg (fun v => p + v) (natural (Algebra.ofId K F) a
      (f (Additive.ofMul (torusAxis i a))) (h (Additive.ofMul (torusAxis i a)))).symm)

end Q484.Mixed
