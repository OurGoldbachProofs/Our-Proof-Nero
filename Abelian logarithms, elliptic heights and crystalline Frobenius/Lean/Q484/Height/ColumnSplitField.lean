import Q484.Height.MarkedTower
import Q484.Height.VectorTorsion

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Height
open Q484.Geometry Q484.Readout

universe u
variable (K M L : Type u) [Field K] [Field M] [Field L]
    [Algebra K M] [Algebra K L] [Algebra M L] [IsScalarTower K M L]
    (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
    (N : ℕ)

local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))
local notation "FinPts" => schemePoints G (Over.mk (fieldSpecMap K M))

theorem split_torsion_onto
    (split : ∀ z : killedBy N ExtPts, ∃ y : FinPts, towerPoints K M L G y = z.val) :
    Function.Surjective (torsionProjection N (towerPoints K M L G)) := by
  intro z
  obtain ⟨y,hy⟩ := split z
  have hyN : N • y = 0 := by
    apply towerPoints_injective K M L G
    rw [map_nsmul,hy,map_zero]
    exact z.property
  exact ⟨⟨y,hyN⟩,Subtype.ext hy⟩

variable (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))

theorem split_division_eq (Q : FinPts) (q : ExtPts)
    (hq : N • q = restrictPoints G (fieldPointArrow K L) R)
    (lift : towerPoints K M L G Q = q) :
    N • Q = restrictPoints G (fieldPointArrow K M) R := by
  apply towerPoints_injective K M L G
  rw [map_nsmul,lift,hq]
  symm
  have h : towerArrow K M L ≫ fieldPointArrow K M = fieldPointArrow K L := by
    apply Over.OverMorphism.ext
    exact Over.w (towerArrow K M L)
  change Additive.ofMul (towerArrow K M L ≫ fieldPointArrow K M ≫ R.toMul) =
    Additive.ofMul (fieldPointArrow K L ≫ R.toMul)
  rw [← Category.assoc,h]

theorem column_split_field (q : ExtPts)
    (hq : N • q = restrictPoints G (fieldPointArrow K L) R)
    (lift : ∃ Q : FinPts, towerPoints K M L G Q = q)
    (splitG : ∀ z : killedBy N ExtPts, ∃ y : FinPts, towerPoints K M L G y = z.val)
    (splitB : ∀ z : killedBy N (schemePoints B (Over.mk (fieldSpecMap K L))),
      ∃ y : schemePoints B (Over.mk (fieldSpecMap K M)), towerPoints K M L B y = z.val) :
    ∃ Q : FinPts, N • Q = restrictPoints G (fieldPointArrow K M) R ∧
      Function.Surjective (torsionProjection N (towerPoints K M L G)) ∧
      Function.Surjective (torsionProjection N (towerPoints K M L B)) := by
  obtain ⟨Q,hQ⟩ := lift
  exact ⟨Q,split_division_eq K M L G N R Q q hq hQ,
    split_torsion_onto K M L G N splitG,split_torsion_onto K M L B N splitB⟩

end Q484.Height
