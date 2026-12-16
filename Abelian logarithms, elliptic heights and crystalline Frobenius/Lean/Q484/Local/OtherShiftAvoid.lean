import Q484.Local.RelativeIncidence

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

private theorem otherShiftAvoid_mem {K L : Type} [Field K] [Field L]
    {A E : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A]
    {Lab Fac Tor : Type} [Fintype Tor] [DecidableEq Tor]
    (s : Spec (.of L) ⟶ Spec (.of K)) (j : E ⟶ A)
    (label : Fac → Tor → (Over.mk s ⟶ A)) (g : ℕ) (S : Finset Lab) (a : Fac)
    (t : ↥S → Tor) (h : S.card = g+1)
    (hm : (fun i => t ((Fintype.equivFinOfCardEq
      (show Fintype.card ↥S = g+1 by simpa using h)).symm i)) ∈
        relativeSchemeIncidence s j label g a) :
    t ∈ relativeSchemeLoci s j label g S a := by
  rw [relativeSchemeLoci, dif_pos h]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩

theorem otherShiftAvoid {K L : Type} [Field K] [Field L]
    {A E : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A]
    {Lab Fac Tor : Type} [Fintype Tor] [DecidableEq Tor]
    [Fintype Lab] [DecidableEq Lab] [Fintype Fac] [DecidableEq Fac]
    (s : Spec (.of L) ⟶ Spec (.of K)) (j : E ⟶ A)
    (label : Fac → Tor → (Over.mk s ⟶ A)) (g : ℕ)
    (f : Lab → Fac → Tor)
    (avoid : f ∉ (Finset.powersetCard (g+1) (Finset.univ : Finset Lab)).biUnion
      (fun S => incidenceSamples S (productLoci (relativeSchemeLoci s j label g S))))
    (a : Fac) (S : Finset Lab)
    (hS : S ∈ Finset.powersetCard (g+1) (Finset.univ : Finset Lab)) :
    ∃ eS : Fin (g+1) ≃ ↥S,
      (Pi.lift (fun r => label a (f (eS r).val a))).left (⊥ : PrimeSpectrum L) ∉
        closure (Set.range (incidenceMap (Fin (g+1)) j).left) := by
  have h := (Finset.mem_powersetCard.mp hS).2
  let e := Fintype.equivFinOfCardEq (show Fintype.card ↥S = g+1 by simpa using h)
  refine ⟨e.symm, fun hm => avoid ?_⟩
  refine Finset.mem_biUnion.mpr ⟨S,hS,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩⟩⟩
  apply otherShiftAvoid_mem s j label g S a _ h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩

end Q484.Local


