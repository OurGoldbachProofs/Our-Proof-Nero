import Q484.Curve.SchemeTrace

namespace Q484.Curve
open Q484.Geometry
open scoped CategoryTheory.MonObj
noncomputable section

variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

/-- Coordinates on the kernel of the sum of the conjugate projections. -/
def sumKernelCoordinates (i : X →+ Y) (hi : Function.Injective i)
    (s : Y ≃+ (Fin 5 → Z))
    (hs : ∀ y, y ∈ i.range ↔ ∑ j, s y j = 0) :
    X ≃+ geometricTrace Z := by
  let f := (s.toAddMonoidHom.comp i).codRestrict (geometricTrace Z)
    (fun x => (hs (i x)).mp ⟨x,rfl⟩)
  refine AddEquiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    exact hi (s.injective (congrArg Subtype.val h))
  · intro z
    have h : s.symm z.val ∈ i.range := by
      rw [hs, s.apply_symm_apply]
      exact z.property
    obtain ⟨x,hx⟩ := h
    refine ⟨x,Subtype.ext ?_⟩
    change s (i x) = z.val
    rw [hx,s.apply_symm_apply]

local notation "Ω" => AlgebraicClosure ℚ
local notation "Epts" => WeierstrassCurve.Affine.Point (descentCurve Ω)

variable [DecidableEq Ω] (A W : AbelianVariety ℚ)
  (i : A.pointsOver Ω →+ W.pointsOver Ω) (hi : Function.Injective i)
  (s : W.pointsOver Ω ≃+ (Fin 5 → Epts))
  (hs : ∀ y, y ∈ i.range ↔ ∑ j, s y j = 0)

theorem sumKernelCoordinates_apply (x : A.pointsOver Ω) :
    (sumKernelCoordinates i hi s hs x).val = s (i x) := rfl

theorem sumKernelCoordinates_galois
    (natural : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (x : A.pointsOver Ω), i (σ • x) = σ • i x)
    (split : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (y : W.pointsOver Ω) (j : Fin 5),
      descentPointMap σ.toRingEquiv.toRingHom (s y j) = s (σ • y) (absoluteFive σ j))
    (σ : Ω ≃ₐ[ℚ] Ω) (x : A.pointsOver Ω) (j : Fin 5) :
    descentPointMap σ.toRingEquiv.toRingHom ((sumKernelCoordinates i hi s hs x).val j) =
      (sumKernelCoordinates i hi s hs (σ • x)).val (absoluteFive σ j) := by
  change descentPointMap _ (s (i x) j) = s (i (σ • x)) _
  rw [natural,split]

end
end Q484.Curve
