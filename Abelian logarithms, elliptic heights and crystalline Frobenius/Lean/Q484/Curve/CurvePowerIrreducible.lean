import Q484.Curve.CurveIrreducible

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
attribute [local instance] pointZariski
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

theorem binary_irreducible {F : Type} [Field F] [IsAlgClosed F]
    (X Y : Over (Spec (.of F))) [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [IrreducibleSpace X.left] [IrreducibleSpace Y.left] :
    IrreducibleSpace (X ⊗ Y).left := by
  let P := X ⊗ Y
  have : LocallyOfFiniteType P.hom := by
    change LocallyOfFiniteType (pullback.fst X.hom Y.hom ≫ X.hom)
    infer_instance
  let m (a : fieldSource F ⟶ X) (b : fieldSource F ⟶ Y) : P.left :=
    pointSupport P (lift a b)
  have hc (b : fieldSource F ⟶ Y) : Continuous (fun a => m a b) := by
    let f : X ⟶ P := lift (𝟙 X) (toUnit X ≫ b)
    have he (a : fieldSource F ⟶ X) : a ≫ f = lift a b := by
      unfold f
      rw [comp_lift,Category.comp_id,← Category.assoc,
        show a ≫ toUnit X = 𝟙 (fieldSource F) from isTerminalTensorUnit.hom_ext _ _,
        Category.id_comp]
    have hi : Topology.IsInducing (pointSupport P) := ⟨rfl⟩
    simpa only [Function.comp_def,he,m] using
      hi.continuous.comp (pointZariski_continuous X P f)
  have hd (a : fieldSource F ⟶ X) : Continuous (m a) := by
    let f : Y ⟶ P := lift (toUnit Y ≫ a) (𝟙 Y)
    have he (b : fieldSource F ⟶ Y) : b ≫ f = lift a b := by
      unfold f
      rw [comp_lift,Category.comp_id,← Category.assoc,
        show b ≫ toUnit Y = 𝟙 (fieldSource F) from isTerminalTensorUnit.hom_ext _ _,
        Category.id_comp]
    have hi : Topology.IsInducing (pointSupport P) := ⟨rfl⟩
    simpa only [Function.comp_def,he,m] using
      hi.continuous.comp (pointZariski_continuous Y P f)
  have hit (U : Set P.left) (hu : IsOpen U) (hn : U.Nonempty) :
      ∃ a b, m a b ∈ U := by
    obtain ⟨z,hz⟩ := (denseRange_pointSupport P).exists_mem_open hu hn
    refine ⟨z ≫ fst X Y,z ≫ snd X Y,?_⟩
    have he : lift (z ≫ fst X Y) (z ≫ snd X Y) = z := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    unfold m
    rwa [he]
  obtain ⟨a,_⟩ := (curve_points_irreducible X).nonempty
  obtain ⟨b,_⟩ := (curve_points_irreducible Y).nonempty
  rw [irreducibleSpace_def]
  change IsIrreducible (Set.univ : Set P.left)
  refine ⟨⟨m a b,trivial⟩,?_⟩
  rintro U V hu hv ⟨u,_,hU⟩ ⟨v,_,hV⟩
  obtain ⟨a₁,b₁,h₁⟩ := hit U hu ⟨u,hU⟩
  obtain ⟨a₂,b₂,h₂⟩ := hit V hv ⟨v,hV⟩
  obtain ⟨c,_,hc₁,hc₂⟩ := (curve_points_irreducible X).2 _ _
    (hu.preimage (hc b₁)) (hv.preimage (hc b₂)) ⟨a₁,trivial,h₁⟩ ⟨a₂,trivial,h₂⟩
  obtain ⟨d,_,hd₁,hd₂⟩ := (curve_points_irreducible Y).2 _ _
    (hu.preimage (hd c)) (hv.preimage (hd c)) ⟨b₁,trivial,hc₁⟩ ⟨b₂,trivial,hc₂⟩
  exact ⟨m c d,trivial,hd₁,hd₂⟩

end Q484.Curve
