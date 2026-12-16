import Q484.JointCrystal.CurveFieldPool

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height Q484.Geometry Q484.Readout

theorem curve_division_lift {E A : Type} [AddCommGroup E] [AddCommGroup A]
    (N : ℕ) (j : E →+ A) (hj : Function.Injective j)
    (onto : Function.Surjective (torsionProjection N j))
    (P Q : E) (hQ : N • Q = P) (X : A) (hX : N • X = j P) :
    ∃ Y : E, N • Y = P ∧ j Y = X := by
  have ht : N • (X - j Q) = 0 := by
    rw [smul_sub,hX,← map_nsmul,hQ,sub_self]
  obtain ⟨T,hT⟩ := onto ⟨X - j Q,ht⟩
  have he : j (T.val + Q) = X := by
    rw [map_add,show j T.val = X - j Q from congrArg Subtype.val hT,sub_add_cancel]
  refine ⟨T.val + Q,hj ?_,he⟩
  rw [map_nsmul,he,hX]

theorem curve_division_sequence {K L : Type} [Field K] [Field L] [Algebra K L]
    (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
    (M : ℕ → Type) [∀ t, Field (M t)] [∀ t, Algebra K (M t)] [∀ t, Algebra (M t) L]
    [∀ t, IsScalarTower K (M t) L] (N : ℕ → ℕ) [∀ t, NeZero (N t)]
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
    (hQ : ∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R)
    (onto : ∀ t, Function.Surjective (torsionProjection (N t) (towerPoints K (M t) L G)))
    (X : ℕ → schemePoints G (Over.mk (fieldSpecMap K L)))
    (hX : ∀ t, N t • X t = restrictPoints G (fieldPointArrow K L) R) :
    ∃ Y : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))),
      (∀ t, N t • Y t = restrictPoints G (fieldPointArrow K (M t)) R) ∧
      (∀ t, towerPoints K (M t) L G (Y t) = X t) := by
  have hi (t : ℕ) : N t • X t =
      towerPoints K (M t) L G (restrictPoints G (fieldPointArrow K (M t)) R) := by
    rw [hX]
    have h : towerArrow K (M t) L ≫ fieldPointArrow K (M t) = fieldPointArrow K L := by
      apply Over.OverMorphism.ext
      exact Over.w (towerArrow K (M t) L)
    change Additive.ofMul (fieldPointArrow K L ≫ R.toMul) =
      Additive.ofMul (towerArrow K (M t) L ≫ fieldPointArrow K (M t) ≫ R.toMul)
    rw [← Category.assoc,h]
  choose Y hY he using fun t => curve_division_lift (N t) (towerPoints K (M t) L G)
    (towerPoints_injective K (M t) L G) (onto t) _ (Q t) (hQ t) (X t) (hi t)
  exact ⟨Y,hY,he⟩

end Q484.JointCrystal
