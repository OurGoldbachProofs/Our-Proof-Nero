import Q484.Rank.CounterProduct
import Q484.Rank.PowerBaseObject
import Q484.Curve.TraceCharts

namespace Q484.Rank
open CategoryTheory CategoryTheory.Limits Q484.Geometry Q484.Curve Module
open scoped CategoryTheory.MonObj CategoryTheory.Obj
local notation "Ω" => AlgebraicClosure ℚ

private theorem square_dimension (E B : AbelianVariety ℚ)
    (hE : finrank ℚ (lieSpace E.variety E.origin) = 1)
    (π : Fin 2 → (B.variety ⟶ E.variety)) [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : Fin 2 => E.variety) B.variety π)) :
    finrank ℚ (lieSpace B.variety B.origin) = 2 := by
  obtain ⟨C,hC⟩ := traceChartOfDim E hE
  let d := fun i => tangentProjection E B (π i)
  let e := LinearEquiv.ofBijective (LinearMap.pi d)
    (liePower_bijective E B π h d (fun i => tangentProjection_point E B (π i)))
  let u := e.trans (LinearEquiv.piCongrRight fun _ => lieParameterEquiv E C hC)
  rw [u.finrank_eq, Module.finrank_pi_fintype]
  simp

set_option maxHeartbeats 900000 in
theorem counter_surface (E : AbelianVariety ℚ)
    (hE : finrank ℚ (lieSpace E.variety E.origin) = 1)
    (P Q : (powerBaseObject E).points) :
    ∃ (B : AbelianVariety ℚ) (π : Fin 2 → (B.variety ⟶ E.variety)),
      (∀ i, IsMonHom (π i)) ∧
      Nonempty (IsLimit (Fan.mk (f := fun _ : Fin 2 => E.variety) B.variety π)) ∧
      finrank ℚ (lieSpace B.variety B.origin) = 2 ∧
      ∃ ρ : Fin 2 → ((powerBaseObject B).variety ⟶ (powerBaseObject E).variety),
      (∀ i, ρ i = (Over.pullback (fieldSpecMap ℚ Ω)).map (π i)) ∧
      (∀ i, IsMonHom (ρ i)) ∧
      Nonempty (IsLimit (Fan.mk (f := fun _ : Fin 2 => (powerBaseObject E).variety)
        (powerBaseObject B).variety ρ)) ∧
      ∃ X : Fin 2 → (powerBaseObject B).points,
      (∀ i j, (X j).toMul ≫ ρ i = (counterColumns P Q j i).toMul) ∧
      ∀ (L : Type) [Field L] (ℓ : (powerBaseObject E).points →+ L),
        (Matrix.of fun i j => ℓ (Additive.ofMul ((X j).toMul ≫ ρ i))) =
          counterMatrix (ℓ P) (ℓ Q) := by
  obtain ⟨B, π, hm, ⟨h⟩⟩ := existsAbelianPower E (Fin 2)
  let F := Over.pullback (fieldSpecMap ℚ Ω)
  let ρ : Fin 2 → ((powerBaseObject B).variety ⟶ (powerBaseObject E).variety) :=
    fun i => F.map (π i)
  let hρ : IsLimit (Fan.mk (f := fun _ : Fin 2 => (powerBaseObject E).variety)
      (powerBaseObject B).variety ρ) :=
    isLimitFanMkObjOfIsLimit F (fun _ : Fin 2 => E.variety) π h
  have hmon (i : Fin 2) : IsMonHom (ρ i) := by
    exact (inferInstance : IsMonHom ((Over.pullback (fieldSpecMap ℚ Ω)).map (π i)))
  exact ⟨B, π, hm, ⟨h⟩, square_dimension E B hE π h, ρ, fun _ => rfl, hmon, ⟨hρ⟩,
    counter_product_points (powerBaseObject E) (powerBaseObject B) ρ hρ P Q⟩

end Q484.Rank
