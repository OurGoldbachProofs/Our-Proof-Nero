import Q484.FourierCut.ActualChart
import Q484.FourierCut.SiteGeometry

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.FourierCut
open Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout Q484.Main


set_option maxHeartbeats 2600000

variable {Idx σ K : Type} [Fintype σ] [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A} {n k N : ℕ} [NeZero N]




variable (exp : (lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) →+ fieldRows E.total ℂ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] (lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))) (t : (lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) ≃ₗ[ℂ] (Fin n → ℂ)) (u : (lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)))
    (C : Idx → RegularChart E.total E.origin σ) (b : Idx → fieldRows E.total ℂ)
    (r : Idx → Fin k) (j : Idx → Option (Fin n))


variable [Fintype Idx]

noncomputable def excludedChart (a : Fin (Fintype.card Idx)) : Set (Fin (Fintype.card (Fin k × Letter (Fin n))) → ℝ) :=
  let i := (Fintype.equivFin Idx).symm a
  {x | (b i + exp (t.symm (gridComplexLift e t u (r i) (j i)
    (fun l => (x l : ℂ))))).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ (C i).U}

theorem actualChart_site (h : complexExponential E exp)
    {δ margin : ℝ} (hδ : 0 < δ) (hm : 0 < margin) :
    ∃ ρ W : ℝ, 0 < ρ ∧ 1 ≤ W ∧
      generatorBalls (actualChart (E := E) exp e t u C b r j)
        (siteDomain δ (excludedChart (E := E) exp e t u C b r j)) margin ρ W := by
  refine actualChart_balls exp e t u C b r j h ?_ hm ?_
  swap
  · intro i x hx
    have hi := hx.2 (Fintype.equivFin Idx i)
    simpa only [excludedChart, Equiv.symm_apply_apply, Set.mem_setOf_eq, not_not] using hi
  · apply (isCompact_Icc (a := (0 : Fin (Fintype.card (Fin k × Letter (Fin n))) → ℝ)) (b := 1)).isBounded.subset
    intro x hx
    exact ⟨fun l => hδ.le.trans (hx.1 l).1,
      fun l => (hx.1 l).2.trans (sub_le_self _ hδ.le)⟩

end Q484.FourierCut



