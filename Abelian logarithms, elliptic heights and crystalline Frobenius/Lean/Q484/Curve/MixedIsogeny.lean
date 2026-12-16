import Q484.Curve.MixedAction
import Q484.Curve.MultiFactorAxes
import Q484.Rank.PolarKernel

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section

variable {F I : Type} [Field F] (A₀ : AbelianVariety F) (A : I → AbelianVariety F)
    (e : I → ℕ) (π : ∀ i, Fin (e i) → (A₀.variety ⟶ (A i).variety))
    [∀ i b, IsMonHom (π i b)]

def mixedArrow : A₀.points →+ (∀ i, Fin (e i) → (A i).points) :=
  AddMonoidHom.pi fun i => AddMonoidHom.pi fun b => geomPointHom A₀ (A i) (π i b)

set_option maxHeartbeats 1200000 in
theorem mixedArrow_isogeny [IsAlgClosed F]
    (P : AbelianVariety F)
    (ρ : ∀ j : Σ i, Fin (e i), P.variety ⟶ (A j.1).variety) [∀ j, IsMonHom (ρ j)]
    (h : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (A j.1).variety) P.variety ρ))
    (f : A₀.variety ⟶ P.variety) [IsMonHom f] [IsFinite f.left] [Surjective f.left]
    (fac : ∀ i b, f ≫ ρ ⟨i,b⟩ = π i b) :
    Function.Surjective (mixedArrow A₀ A e π) ∧ Finite (mixedArrow A₀ A e π).ker := by
  let E := mixedPointEquiv (fun j : Σ i, Fin (e i) => A j.1) P ρ h
  have proj (x : A₀.points) (i : I) (b : Fin (e i)) :
      mixedArrow A₀ A e π x i b = E (mapPoints A₀ P f x) ⟨i,b⟩ := by
    apply Additive.toMul.injective
    change x.toMul ≫ π i b = (x.toMul ≫ f) ≫ ρ ⟨i,b⟩
    rw [Category.assoc, fac]
  constructor
  · intro y
    obtain ⟨z,hz⟩ := E.surjective (fun j => y j.1 j.2)
    obtain ⟨x,hx⟩ := mapPoints_surjective A₀ P f z
    refine ⟨x, ?_⟩
    funext i b
    rw [proj,hx,hz]
  · have hle : (mixedArrow A₀ A e π).ker ≤ (mapPoints A₀ P f).ker := by
      intro x hx
      change mixedArrow A₀ A e π x = 0 at hx
      change mapPoints A₀ P f x = 0
      apply E.injective
      rw [map_zero]
      funext ⟨i,b⟩
      exact (proj x i b).symm.trans (congrFun (congrFun hx i) b)
    letI := mapPoints_finite_ker A₀ P f
    exact Finite.of_injective (fun x : (mixedArrow A₀ A e π).ker =>
      (⟨x.val, hle x.property⟩ : (mapPoints A₀ P f).ker))
      (fun _ _ hxy => Subtype.ext (congrArg (fun z : (mapPoints A₀ P f).ker => z.val) hxy))

end
end Q484.Curve


