import Q484.Local.IncidenceMap
import Q484.Local.FiniteCover

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local
noncomputable section

variable {K : Type} [Field K] {A E : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A]
  {Lab Fac Tor : Type} [Fintype Tor] [DecidableEq Tor] (j : E ⟶ A)
  (label : Fac → Tor → (fieldSource K ⟶ A)) (g : ℕ)

/-- The fixed closed incidence locus is independent of the sampled indices. -/
def schemeIncidence (a : Fac) : Finset (Fin (g+1) → Tor) :=
  Finset.univ.filter fun t =>
    pointSupport (incidencePower (Fin (g+1)) A) (Pi.lift (fun i => label a (t i))) ∈
      closure (Set.range (incidenceMap (Fin (g+1)) j).left)

def schemeLoci (S : Finset Lab) (a : Fac) : Finset (↥S → Tor) :=
  if h : S.card = g+1 then
    let e := Fintype.equivFinOfCardEq (show Fintype.card ↥S = g+1 by simpa using h)
    Finset.univ.filter fun t => (fun i => t (e.symm i)) ∈ schemeIncidence j label g a
  else ∅

theorem schemeLoci_count {B : ℕ} (bound : ∀ a, (schemeIncidence j label g a).card ≤ B)
    (S : Finset Lab) (h : S.card = g+1) (a : Fac) :
    (schemeLoci j label g S a).card ≤ B := by
  let e := Fintype.equivFinOfCardEq (show Fintype.card ↥S = g+1 by simpa using h)
  let f : (↥S → Tor) → Fin (g+1) → Tor := fun t i => t (e.symm i)
  have hinj : Function.Injective f := by
    intro u v he
    funext i
    simpa [f] using congrFun he (e i)
  rw [← Finset.card_image_of_injective _ hinj]
  refine (Finset.card_le_card ?_).trans (bound a)
  intro u hu
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
  rw [schemeLoci, dif_pos h] at ht
  exact (Finset.mem_filter.mp ht).2

theorem schemeLoci_cover (S : Finset Lab) (h : S.card = g+1) (a : Fac) (t : ↥S → Tor)
    (hbad : ∃ x : fieldSource K ⟶ A, ∀ i, ∃ y : fieldSource K ⟶ E,
      y ≫ j = label a (t i) * x) :
    t ∈ schemeLoci j label g S a := by
  rw [schemeLoci, dif_pos h]
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  obtain ⟨x,hx⟩ := hbad
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, subset_closure
    (incidenceMap_bad_support j _ ⟨x,fun _ => hx _⟩)⟩

theorem schemeLoci_empty [Fintype Lab] [DecidableEq Lab] [Fintype Fac] [DecidableEq Fac]
    (f : Lab → Fac → Tor)
    (avoid : f ∉ (Finset.powersetCard (g+1) (Finset.univ : Finset Lab)).biUnion
      (fun S => incidenceSamples S (productLoci (schemeLoci j label g S)))) :
    ∀ a, ∀ S ∈ Finset.powersetCard (g+1) (Finset.univ : Finset Lab),
      ¬ ∃ x : fieldSource K ⟶ A, ∀ i ∈ S, ∃ y : fieldSource K ⟶ E,
        y ≫ j = label a (f i a) * x :=
  product_empty_intersection g f (schemeLoci j label g)
    (fun a t x => ∃ y : fieldSource K ⟶ E, y ≫ j = label a t * x)
    (schemeLoci_cover j label g) avoid

end
end Q484.Local
