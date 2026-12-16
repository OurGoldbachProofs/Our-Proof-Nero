import Q484.Local.IncidenceMap
import Q484.Local.FiniteCover

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local
noncomputable section

variable {K L : Type} [Field K] [Field L] {A E : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A]
  {Lab Fac Tor : Type} [Fintype Tor] [DecidableEq Tor] (s : Spec (.of L) ⟶ Spec (.of K)) (j : E ⟶ A)
  (label : Fac → Tor → (Over.mk s ⟶ A)) (g : ℕ)

theorem relativeIncidence_bad_support {κ : Type} [Finite κ]
    (t : κ → (Over.mk s ⟶ A))
    (h : ∃ x : Over.mk s ⟶ A, ∀ i, ∃ y : Over.mk s ⟶ E, y ≫ j = t i * x) :
    (Pi.lift t).left (⊥ : PrimeSpectrum L) ∈
      closure (Set.range (incidenceMap κ j).left) := by
  obtain ⟨z, hz⟩ := (incidenceMap_range j t).mpr h
  change z ≫ incidenceMap κ j = Pi.lift t at hz
  rw [← hz]
  exact subset_closure ⟨z.left (⊥ : PrimeSpectrum L), rfl⟩
/-- The fixed closed incidence locus is independent of the sampled indices. -/
def relativeSchemeIncidence (a : Fac) : Finset (Fin (g+1) → Tor) :=
  Finset.univ.filter fun t =>
    (Pi.lift (fun i => label a (t i))).left (⊥ : PrimeSpectrum L) ∈
      closure (Set.range (incidenceMap (Fin (g+1)) j).left)

def relativeSchemeLoci (S : Finset Lab) (a : Fac) : Finset (↥S → Tor) :=
  if h : S.card = g+1 then
    let e := Fintype.equivFinOfCardEq (show Fintype.card ↥S = g+1 by simpa using h)
    Finset.univ.filter fun t => (fun i => t (e.symm i)) ∈ relativeSchemeIncidence s j label g a
  else ∅

theorem relativeSchemeLoci_count {B : ℕ} (bound : ∀ a, (relativeSchemeIncidence s j label g a).card ≤ B)
    (S : Finset Lab) (h : S.card = g+1) (a : Fac) :
    (relativeSchemeLoci s j label g S a).card ≤ B := by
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
  rw [relativeSchemeLoci, dif_pos h] at ht
  exact (Finset.mem_filter.mp ht).2

theorem relativeSchemeLoci_cover (S : Finset Lab) (h : S.card = g+1) (a : Fac) (t : ↥S → Tor)
    (hbad : ∃ x : Over.mk s ⟶ A, ∀ i, ∃ y : Over.mk s ⟶ E,
      y ≫ j = label a (t i) * x) :
    t ∈ relativeSchemeLoci s j label g S a := by
  rw [relativeSchemeLoci, dif_pos h]
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  obtain ⟨x,hx⟩ := hbad
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, relativeIncidence_bad_support s j _ ⟨x,fun _ => hx _⟩⟩

theorem relativeSchemeLoci_empty [Fintype Lab] [DecidableEq Lab] [Fintype Fac] [DecidableEq Fac]
    (f : Lab → Fac → Tor)
    (avoid : f ∉ (Finset.powersetCard (g+1) (Finset.univ : Finset Lab)).biUnion
      (fun S => incidenceSamples S (productLoci (relativeSchemeLoci s j label g S)))) :
    ∀ a, ∀ S ∈ Finset.powersetCard (g+1) (Finset.univ : Finset Lab),
      ¬ ∃ x : Over.mk s ⟶ A, ∀ i ∈ S, ∃ y : Over.mk s ⟶ E,
        y ≫ j = label a (f i a) * x :=
  product_empty_intersection g f (relativeSchemeLoci s j label g)
    (fun a t x => ∃ y : Over.mk s ⟶ E, y ≫ j = label a t * x)
    (relativeSchemeLoci_cover s j label g) avoid

end
end Q484.Local
