import Q484.Geometry.Points
import Q484.Geometry.Zariski

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Local
noncomputable section
universe u
variable {K : Type u} [Field K] {A E T : Over (Spec (.of K))}
    [GrpObj A] [IsCommMonObj A] (κ : Type) [Finite κ] (j : E ⟶ A)

abbrev incidencePower (X : Over (Spec (.of K))) := ∏ᶜ fun _ : κ => X

/-- The map on the actual product over the ground field. -/
def incidenceMap : A ⨯ incidencePower κ E ⟶ incidencePower κ A :=
  Pi.lift fun i : κ =>
    ((prod.snd ≫ Pi.π (fun _ : κ => E) i ≫ j) / prod.fst)

variable {κ}

theorem incidenceMap_coord (z : T ⟶ A ⨯ incidencePower κ E) (i : κ) :
    z ≫ incidenceMap κ j ≫ Pi.π (fun _ : κ => A) i =
    (z ≫ prod.snd ≫ Pi.π (fun _ : κ => E) i ≫ j) / (z ≫ prod.fst) := by
  unfold incidenceMap
  rw [Pi.lift_comp_π]
  exact congrArg Additive.toMul (map_sub (restrictPoints A z)
    (Additive.ofMul (prod.snd ≫ Pi.π (fun _ : κ => E) i ≫ j))
    (Additive.ofMul prod.fst))

theorem incidenceMap_points (x : T ⟶ A) (y : κ → (T ⟶ E)) :
    prod.lift x (Pi.lift y) ≫ incidenceMap κ j =
      Pi.lift (fun i => (y i ≫ j) / x) := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, incidenceMap_coord, prod.lift_snd_assoc,
    Pi.lift_comp_π_assoc, prod.lift_fst, Pi.lift_comp_π]

theorem incidenceMap_range (t : κ → (T ⟶ A)) :
    Pi.lift t ∈ Set.range (fun z : T ⟶ A ⨯ incidencePower κ E => z ≫ incidenceMap κ j) ↔
      ∃ x : T ⟶ A, ∀ i, ∃ y : T ⟶ E, y ≫ j = t i * x := by
  constructor
  · rintro ⟨z, hz⟩
    change z ≫ incidenceMap κ j = Pi.lift t at hz
    refine ⟨z ≫ prod.fst, fun i => ⟨z ≫ prod.snd ≫ Pi.π (fun _ : κ => E) i, ?_⟩⟩
    have h := incidenceMap_coord j z i
    rw [← Category.assoc, hz, Pi.lift_comp_π] at h
    simp only [Category.assoc]
    exact div_eq_iff_eq_mul.mp h.symm
  · rintro ⟨x, hx⟩
    choose y hy using hx
    refine ⟨prod.lift x (Pi.lift y), ?_⟩
    change prod.lift x (Pi.lift y) ≫ incidenceMap κ j = Pi.lift t
    rw [incidenceMap_points]
    simp_rw [hy, mul_div_cancel_right]

theorem incidenceMap_bad_support (t : κ → (fieldSource K ⟶ A))
    (h : ∃ x : fieldSource K ⟶ A, ∀ i, ∃ y : fieldSource K ⟶ E, y ≫ j = t i * x) :
    pointSupport (incidencePower κ A) (Pi.lift t) ∈ Set.range (incidenceMap κ j).left := by
  obtain ⟨z, hz⟩ := (incidenceMap_range j t).mpr h
  change z ≫ incidenceMap κ j = Pi.lift t at hz
  rw [← hz]
  exact ⟨pointSupport _ z, rfl⟩

end
end Q484.Local
