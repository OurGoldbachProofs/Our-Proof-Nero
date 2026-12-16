import Q484.Height.ExtensionPoints
import Q484.Height.BaerFrame

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {X Y B S T : Over (Spec (.of K))}
  [GrpObj X] [IsCommMonObj X] [GrpObj Y] [IsCommMonObj Y]
  [GrpObj B] [IsCommMonObj B] [GrpObj T] [IsCommMonObj T]

local notation "Pts" => Over.mk (fieldSpecMap K L)

/-- On the pullback of the fibre product the two torus projections
are l and d. The sum arrow restricts to their product. -/
theorem baer_unique (inclusion : S ⟶ X) (j : T ⟶ Y) [Mono j] [IsMonHom j]
    (p : X ⟶ B) (q : Y ⟶ B) [EffectiveEpi p.left] [IsMonHom p] [IsMonHom q]
    (src : ∀ U (a : U ⟶ X), a ≫ p = 1 → ∃ b, b ≫ inclusion = a)
    (dst : ∀ U (a : U ⟶ Y), a ≫ q = 1 → ∃ b, b ≫ j = a)
    (rigid : ∀ t : B ⟶ T, (1 : fieldSource K ⟶ B) ≫ t = 1 → t = 1)
    (zero : j ≫ q = 1)
    (f g : X ⟶ Y) (δ : X ⟶ T) [IsMonHom f] [IsMonHom g]
    [IsMonHom (δ ≫ j)] [IsMonHom (g * (δ ≫ j))]
    (l d : S ⟶ T) (sum : inclusion ≫ f = (l * d) ≫ j)
    (left : inclusion ≫ g = l ≫ j) (right : inclusion ≫ δ = d)
    (overF : f ≫ q = p) (overG : g ≫ q = p) :
    f = g * (δ ≫ j) := by
  apply extension_unique inclusion j p q f _ src dst rigid
  · have hm := map_add (restrictPoints Y inclusion) (Additive.ofMul g) (Additive.ofMul (δ ≫ j))
    change Additive.ofMul (inclusion ≫ (g * (δ ≫ j))) =
      Additive.ofMul ((inclusion ≫ g) * (inclusion ≫ (δ ≫ j))) at hm
    rw [Additive.ofMul.injective hm, sum, left, ← Category.assoc inclusion δ, right,
      MonObj.mul_comp l d j]
  · have hz := map_zero (restrictPoints B δ)
    change Additive.ofMul (δ ≫ (1 : T ⟶ B)) = Additive.ofMul (1 : X ⟶ B) at hz
    rw [MonObj.mul_comp g (δ ≫ j) q, Category.assoc δ j, zero,
      Additive.ofMul.injective hz, mul_one, overG, overF]

/-- Evaluate the geometric identity at the common lift of (a,z).
Only the three separate coordinate formulas are required. -/
theorem baer_unique_compat {A U V W M D : Type} [AddCommGroup A]
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup M] [AddCommGroup D]
    (N : ℕ) (p : U →+ A) (s : V →+ A) (r : W →+ A)
    (F : baerFibre p s →+ W) (base : ∀ z, r (F z) = p z.val.1)
    (φ : nPullback N r ≃+ D) (θ : nPullback N p ≃+ D)
    (ψ : nPullback N s ≃+ (A × M)) (i : M →+ D)
    (f g h : X ⟶ Y) [IsMonHom f] [IsMonHom g] [IsMonHom h]
    (unique : f = g * h) (v : schemePoints Y Pts →+ D)
    (a : A) (z : baerFibre p s) (ha : N • a = p z.val.1)
    (x : schemePoints X Pts)
    (sum : v (mapFieldPoints f x) =
      φ (baerPoint N r a (F z) (ha.trans (base z).symm)))
    (first : v (mapFieldPoints g x) = θ (baerPoint N p a z.val.1 ha))
    (second : v (mapFieldPoints h x) =
      i (ψ (baerPoint N s a z.val.2 (ha.trans z.property))).2) :
    φ (baerPoint N r a (F z) (ha.trans (base z).symm)) =
      θ (baerPoint N p a z.val.1 ha) +
        i (ψ (baerPoint N s a z.val.2 (ha.trans z.property))).2 := by
  have he : mapFieldPoints f x = mapFieldPoints g x + mapFieldPoints h x := by
    change Additive.ofMul (x.toMul ≫ f) = _
    rw [unique]
    exact map_add (restrictPoints Y x.toMul) (Additive.ofMul g) (Additive.ofMul h)
  rw [← sum, he, map_add, first, second]

end Q484.Height
