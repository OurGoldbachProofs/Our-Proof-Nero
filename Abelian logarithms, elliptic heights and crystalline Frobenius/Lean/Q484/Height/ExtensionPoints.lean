import Q484.Height.ExtensionUnique
import Q484.Geometry.Galois

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {X Y A S T : Over (Spec (.of K))}
  [GrpObj X] [IsCommMonObj X] [GrpObj Y] [IsCommMonObj Y]
  [GrpObj A] [IsCommMonObj A] [GrpObj T] [IsCommMonObj T]
  (i : S ⟶ X) (j : T ⟶ Y) [Mono j] [IsMonHom j]
  (p : X ⟶ A) (q : Y ⟶ A) [EffectiveEpi p.left] [IsMonHom p] [IsMonHom q]
  (src : ∀ U (a : U ⟶ X), a ≫ p = 1 → ∃ b, b ≫ i = a)
  (dst : ∀ U (a : U ⟶ Y), a ≫ q = 1 → ∃ b, b ≫ j = a)
  (rigid : ∀ t : A ⟶ T, (1 : fieldSource K ⟶ A) ≫ t = 1 → t = 1)

local notation "Pts" => Over.mk (fieldSpecMap K L)

include src dst rigid in
theorem extension_points (f g : X ⟶ Y) [IsMonHom f] [IsMonHom g]
    (kernel : i ≫ f = i ≫ g) (quotient : f ≫ q = g ≫ q)
    {U V : Type*} (x : U → schemePoints X Pts) (v : schemePoints Y Pts → V) (u : U) :
    v (mapFieldPoints f (x u)) = v (mapFieldPoints g (x u)) := by
  have h := extension_unique i j p q f g src dst rigid kernel quotient
  subst g
  rfl

include src dst rigid in
theorem extension_twist (f g : X ⟶ Y) [IsMonHom f] [IsMonHom g]
    (kernel : i ≫ f = i ≫ g) (quotient : f ≫ q = g ≫ q)
    (σ : L ≃ₐ[K] L) {U V : Type*}
    (x : U → schemePoints X Pts) (v : schemePoints Y Pts → V) (u : U) :
    v (mapFieldPoints f (σ • x u)) = v (σ • mapFieldPoints g (x u)) := by
  rw [← mapFieldPoints_smul]
  exact extension_points i j p q src dst rigid f g kernel quotient
    (fun a => σ • x a) v u

include src dst rigid in
/-- Baer compatibility on a common source. The two summands are the
arrows pulled back to that source before taking the target group law. -/
theorem extension_baer_points (f g h : X ⟶ Y)
    [IsMonHom f] [IsMonHom g] [IsMonHom h] [IsMonHom (g * h)]
    (kernel : i ≫ f = i ≫ (g * h)) (quotient : f ≫ q = (g * h) ≫ q)
    {U V : Type*} (x : U → schemePoints X Pts) (v : schemePoints Y Pts → V) (u : U) :
    v (mapFieldPoints f (x u)) = v (mapFieldPoints g (x u) + mapFieldPoints h (x u)) := by
  rw [extension_points i j p q src dst rigid f (g * h) kernel quotient x v u]
  exact congrArg v (map_add (restrictPoints Y (x u).toMul)
    (Additive.ofMul g) (Additive.ofMul h))

end Q484.Height

