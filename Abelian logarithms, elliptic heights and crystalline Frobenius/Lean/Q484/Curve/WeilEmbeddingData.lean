import Q484.Curve.WeilGalois
import Q484.Curve.AbsoluteFive

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section

def reindexWeilProduct {C : Type*} [Category C] {X Y : C}
    {I J : Type*} (e : J ≃ I) (p : I → (X ⟶ Y))
    (h : IsLimit (Fan.mk (f := fun _ : I => Y) X p)) :
    IsLimit (Fan.mk (f := fun _ : J => Y) X (fun j => p (e j))) := by
  refine Fan.IsLimit.mk _ (fun s => Fan.IsLimit.lift h (fun i => s.proj (e.symm i))) ?_ ?_
  · intro s j
    change Fan.IsLimit.lift h (fun i => s.proj (e.symm i)) ≫ p (e j) = s.proj j
    exact (Fan.IsLimit.fac h (fun i => s.proj (e.symm i)) (e j)).trans
      (congrArg s.proj (e.symm_apply_apply j))
  · intro s m hm
    apply Fan.IsLimit.hom_ext h
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    change m ≫ p (e j) = Fan.IsLimit.lift h (fun i => s.proj (e.symm i)) ≫ p (e j)
    rw [show Fan.IsLimit.lift h (fun i => s.proj (e.symm i)) ≫ p (e j) =
      s.proj (e.symm (e j)) from Fan.IsLimit.fac h _ _,e.symm_apply_apply]
    exact hm j

local notation "Ω" => AlgebraicClosure ℚ
local notation "Emb" => (DescentField →ₐ[ℚ] Ω)

/- The index on a split Weil restriction is an embedding of the quintic field.
   Relabel it by the same equivalence used by globalPointTrace. -/
theorem weil_embedding_data (W E : AbelianVariety ℚ)
    (f : W.variety ⟶ E.variety)
    (u : Emb → (ambientBase W.variety Ω ⟶ ambientBase E.variety Ω))
    (ht : (Over.pullback (fieldSpecMap ℚ Ω)).map f = ∏ j, u j)
    (hs : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (j : Emb),
      baseGaloisMap W Ω σ ≫ (u (σ.toAlgHom.comp j)).left = (u j).left ≫ baseGaloisMap E Ω σ) :
    (Over.pullback (fieldSpecMap ℚ Ω)).map f = (∏ j, u (algebraicFive j)) ∧
    ∀ (σ : Ω ≃ₐ[ℚ] Ω) (j : Fin 5),
      baseGaloisMap W Ω σ ≫ (u (algebraicFive (absoluteFive σ j))).left =
        (u (algebraicFive j)).left ≫ baseGaloisMap E Ω σ := by
  refine ⟨ht.trans (Fintype.prod_equiv algebraicFive _ u (fun _ => rfl)).symm,?_⟩
  intro σ j
  rw [absoluteFiveApply]
  exact hs σ (algebraicFive j)

end
end Q484.Curve
