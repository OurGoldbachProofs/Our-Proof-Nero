import Q484.Local.OtherAcceptance
import Q484.Local.OtherBaseCost
import Q484.Local.CertificateBudget
import Q484.Local.ReceivingAcceptance
open CategoryTheory AlgebraicGeometry NumberField Finset Module
open Q484.Geometry Q484.Division Q484.Readout
open scoped CategoryTheory.MonObj Classical Fin.CommRing

namespace Q484.Local
set_option maxHeartbeats 2500000

theorem otherProximity {K F P : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [Fintype P] [DecidableEq P]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {n N : ℕ} [NeZero N] {x₀ : fieldSource K ⟶ E.total}
    (C : RegularChart E.total x₀ ρ) (Q : fieldRows E.total F)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (recv : Finset (FinitePlace F)) (g : ℕ)
    (incidence : Finset (P → Option (Fin n) → Fin n → ZMod N))
    (M : ℕ) (d G Hf : ℝ) (hM : 0 < M) (hd : 0 ≤ d)
    (dist : ∀ y, chartKeep C Q label y → Option (Fin n) → FinitePlace F → ℝ)
    (localBound : ∀ y (h : chartKeep C Q label y) j (v : FinitePlace F) t,
      v (sectionValue C.U (C.coord t) (gridBlock Q label y j).toMul.left (h j)) ≤
        Real.exp (Real.log ((v (M:F))⁻¹) + d * (dist y h j v +
          (Real.log ((v (M:F))⁻¹) + Real.log ((v (N:F))⁻¹)))))
    (budget : Real.log M + d * (Real.log M + Real.log N) +
      (Fintype.card (Option (Fin n)) : ℝ) * ((Fintype.card P).choose (g+1) : ℝ) * (d*G)
      ≤ Hf - Real.log N)
    (cert : ∀ f ∉ incidence, Function.Injective f →
      ∃ cost : FinitePlace F → Option (Fin n) → Finset P → ℝ,
        (∀ v j (S : Finset P), S.card = g+1 → 0 ≤ cost v j S) ∧
        (∀ j (S : Finset P), S.card = g+1 → ∀ q : Finset (FinitePlace F),
          ∑ v ∈ q, cost v j S / finrank ℚ F ≤ G) ∧
        ∀ v ∉ recv, ∀ (x : FullGrid (Fin n) N) (j : Option (Fin n)) (S : Finset P),
          S.card = g+1 → ∃ i ∈ S,
          let y := x + gridTorsionEmbed (Fin n) N (f i)
          ∀ h : chartKeep C Q label y, dist y h j v ≤ cost v j S) :
    ∃ good : (P → Option (Fin n) → Fin n → ZMod N) → FinitePlace F → FullGrid (Fin n) N → Prop,
      (∀ f ∉ incidence, Function.Injective f → ∀ v ∉ recv, ∀ x,
        (univ.filter fun i => ¬ good f v (x + gridTorsionEmbed (Fin n) N (f i))).card ≤
          Fintype.card (Option (Fin n)) * g) ∧
      ∀ f ∉ incidence, Function.Injective f →
        ∃ weight : FinitePlace F → ℝ, (∀ v, 0 ≤ weight v) ∧
          (∀ q, coefficientCost q weight (fun _ => 0) ≤ Hf - Real.log N) ∧
          ∀ v ∉ recv, ∀ y, good f v y → ∀ (h : chartKeep C Q label y) j t,
            v (sectionValue C.U (C.coord t) (gridBlock Q label y j).toMul.left (h j)) ≤
              Real.exp (weight v) := by
  refine otherAcceptance C Q label recv g incidence _ (d*G) Hf budget ?_
  intro f hf hi
  obtain ⟨cost,hn,hc,hit⟩ := cert f hf hi
  refine ⟨otherBase M N d,fun v j S => d * cost v j S,otherBase_nonneg M N d hd,
    otherBaseCost M N d hM (NeZero.pos N) hd,fun v j S hS => mul_nonneg hd (hn v j S hS),?_,?_⟩
  · intro j S hS q
    simpa only [Finset.mul_sum, mul_div_assoc] using mul_le_mul_of_nonneg_left (hc j S hS q) hd
  intro v hv x j S hS
  obtain ⟨i,hiS,hh⟩ := hit v hv x j S hS
  refine ⟨i,hiS,?_⟩
  intro y h t
  refine (localBound y h j v t).trans (Real.exp_le_exp.mpr ?_)
  unfold otherBase
  linarith only [mul_le_mul_of_nonneg_left (show dist y h j v ≤ cost v j S from hh h) hd]

end Q484.Local
