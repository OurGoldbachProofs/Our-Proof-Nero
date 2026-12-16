import Mathlib

namespace Q484.Geometry

variable {K A B C : Type*} [Field K] [CommRing A] [CommRing B] [CommRing C]
  [Algebra K A] [Algebra K B] [Algebra K C]
  [Module A K] [Module B K] [Module C K]
  [SMulCommClass K A K] [SMulCommClass K B K] [SMulCommClass K C K]

/-- The coefficient module is the residue field at the given rational point. -/
def residueAction (x : A →ₐ[K] K) : Prop := ∀ a : A, ∀ t : K, a • t = x a * t

/-- Differential on rational tangent vectors, in the coordinate-ring direction. -/
def tangentMapAt (x : A →ₐ[K] K) (y : B →ₐ[K] K)
    (hx : residueAction x) (hy : residueAction y)
    (f : A →ₐ[K] B) (h : y.comp f = x) :
    Derivation K B K →ₗ[K] Derivation K A K where
  toFun D :=
    { toLinearMap := D.toLinearMap.comp f.toLinearMap
      map_one_eq_zero' := by
        change D (f 1) = 0
        rw [map_one, D.map_one_eq_zero]
      leibniz' := by
        intro a b
        change D (f (a * b)) = a • D (f b) + b • D (f a)
        rw [map_mul, D.leibniz, hy (f a), hy (f b), hx a, hx b, ← h] <;>
          rfl }
  map_add' _ _ := Derivation.ext fun _ => rfl
  map_smul' _ _ := Derivation.ext fun _ => rfl

variable (x : A →ₐ[K] K) (y : B →ₐ[K] K) (z : C →ₐ[K] K)
  (hx : residueAction x) (hy : residueAction y) (hz : residueAction z)

@[simp] theorem tangentMapAt_apply (f : A →ₐ[K] B) (h : y.comp f = x)
    (D : Derivation K B K) (a : A) :
    tangentMapAt x y hx hy f h D a = D (f a) := rfl

@[simp] theorem tangentMapAt_id :
    tangentMapAt x x hx hx (AlgHom.id K A) rfl = LinearMap.id :=
  LinearMap.ext fun _ => Derivation.ext fun _ => rfl

theorem tangentMapAt_comp (f : A →ₐ[K] B) (g : B →ₐ[K] C)
    (hf : y.comp f = x) (hg : z.comp g = y) :
    tangentMapAt x z hx hz (g.comp f)
      (by change (z.comp g).comp f = x; rw [hg, hf]) =
      (tangentMapAt x y hx hy f hf).comp (tangentMapAt y z hy hz g hg) :=
  LinearMap.ext fun _ => Derivation.ext fun _ => rfl

end Q484.Geometry

