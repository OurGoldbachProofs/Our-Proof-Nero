import Q484.Spread.AffineCover
import Q484.Spread.Fpqc

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q484.Spread
noncomputable section

variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) (U : X.OpenCover)

abbrev overlapSource (p : U.I₀ × U.I₀ × Bool) : U.I₀ ⊕ (U.I₀ × U.I₀) :=
  .inr (p.1, p.2.1)

def overlapTarget : U.I₀ × U.I₀ × Bool → U.I₀ ⊕ (U.I₀ × U.I₀)
  | (i, _, false) => .inl i
  | (_, j, true) => .inl j

def overlapArrow : ∀ p, coverDiagram f U (overlapSource U p) ⟶
    coverDiagram f U (overlapTarget U p)
  | (i, j, false) => coverFirst f U i j
  | (i, j, true) => coverSecond f U i j

theorem overlapArrow_open (p : U.I₀ × U.I₀ × Bool) :
    IsOpenImmersion (overlapArrow f U p).left := by
  obtain ⟨i, j, b⟩ := p
  cases b
  · exact inferInstanceAs (IsOpenImmersion (pullback.fst (U.f i) (U.f j)))
  · exact inferInstanceAs (IsOpenImmersion (pullback.snd (U.f i) (U.f j)))

structure CoverModel (E : Type) [Field E] [Algebra E K] where
  obj : U.I₀ ⊕ (U.I₀ × U.I₀) → Over (Spec (.of E))
  affine : ∀ i, IsAffine (obj i).left
  finiteType : ∀ i, LocallyOfFiniteType (obj i).hom
  model : ∀ i, Model (obj i) (coverDiagram f U i)
  arrow : ∀ p, obj (overlapSource U p) ⟶ obj (overlapTarget U p)
  compatibility : ∀ p, (overlapArrow f U p).left ≫ (model (overlapTarget U p)).proj =
    (model (overlapSource U p)).proj ≫ (arrow p).left

namespace CoverModel
variable {f U} {E : Type} [Field E] [Algebra E K] (C : CoverModel f U E)

instance arrow_open (p : U.I₀ × U.I₀ × Bool) : IsOpenImmersion (C.arrow p).left :=
  (C.model (overlapSource U p)).descend_map (C.model (overlapTarget U p)) (C.arrow p)
    (overlapArrow f U p) (C.compatibility p) @IsOpenImmersion (overlapArrow_open f U p)

theorem arrow_cartesian (p : U.I₀ × U.I₀ × Bool) :
    IsPullback (overlapArrow f U p).left (C.model (overlapSource U p)).proj
      (C.model (overlapTarget U p)).proj (C.arrow p).left :=
  (C.model (overlapSource U p)).cartesian_map (C.model (overlapTarget U p))
    (C.arrow p) (overlapArrow f U p) (C.compatibility p)

end CoverModel
end
end Q484.Spread
