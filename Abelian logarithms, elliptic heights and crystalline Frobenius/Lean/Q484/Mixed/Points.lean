import Q484.Geometry.Abelian
import Q484.Geometry.Galois

namespace Q484.Mixed
open Q484.Geometry
open scoped CategoryTheory.MonObj
noncomputable section
universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  (A : AbelianVariety K) (Idx : Type u)

/-- Points of the split semiabelian product in additive notation. -/
abbrev productPoints (F : Type u) [Field F] [Algebra K F] :=
  A.pointsOver F × Additive (Idx → Fˣ)

def extendMarked : (A.points × Additive (Idx → Kˣ)) →+ productPoints A Idx L where
  toFun x := (A.extend L x.1, Additive.ofMul
    (fun i => Units.map (algebraMap K L).toMonoidHom (x.2.toMul i)))
  map_zero' := by
    apply Prod.ext
    · exact map_zero _
    · apply Additive.toMul.injective
      funext i
      exact map_one (Units.map (algebraMap K L).toMonoidHom)
  map_add' x y := by
    apply Prod.ext
    · exact map_add _ _ _
    · apply Additive.toMul.injective
      funext i
      exact map_mul (Units.map (algebraMap K L).toMonoidHom) _ _

theorem extendMarked_injective :
    Function.Injective (extendMarked (L := L) A Idx) := by
  intro x y h
  apply Prod.ext
  · exact A.extend_injective L (congrArg Prod.fst h)
  · apply Additive.toMul.injective
    funext i
    apply Units.ext
    apply (algebraMap K L).injective
    exact congrArg (fun z : productPoints A Idx L => ((z.2.toMul i : Lˣ) : L)) h

def act (σ : L ≃ₐ[K] L) : productPoints A Idx L →+ productPoints A Idx L where
  toFun x := (σ • x.1, Additive.ofMul
    (fun i => Units.map σ.toRingEquiv.toRingHom.toMonoidHom (x.2.toMul i)))
  map_zero' := by
    apply Prod.ext
    · exact smul_zero σ
    · apply Additive.toMul.injective
      funext i
      exact map_one (Units.map σ.toRingEquiv.toRingHom.toMonoidHom)
  map_add' x y := by
    apply Prod.ext
    · exact smul_add σ _ _
    · apply Additive.toMul.injective
      funext i
      exact map_mul (Units.map σ.toRingEquiv.toRingHom.toMonoidHom) _ _

theorem act_marked (σ : L ≃ₐ[K] L) (x : A.points × Additive (Idx → Kˣ)) :
    act A Idx σ (extendMarked A Idx x) = extendMarked A Idx x := by
  apply Prod.ext
  · exact smul_extendPoints σ x.1
  · apply Additive.toMul.injective
    funext i
    apply Units.ext
    exact σ.commutes _

theorem act_division (σ : L ≃ₐ[K] L) (x : A.points × Additive (Idx → Kˣ))
    (q : productPoints A Idx L) (N : ℕ) (hq : N • q = extendMarked A Idx x) :
    N • (act A Idx σ q - q) = 0 := by
  exact (smul_sub N (act A Idx σ q) q).trans (sub_eq_zero.mpr
    ((map_nsmul (act A Idx σ) N q).symm.trans (by rw [hq, act_marked])))

end
end Q484.Mixed


