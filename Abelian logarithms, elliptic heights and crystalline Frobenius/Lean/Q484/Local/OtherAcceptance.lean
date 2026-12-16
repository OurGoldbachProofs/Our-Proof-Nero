import Q484.Local.OtherFiber
import Q484.Local.CertificateBudget
import Q484.Local.ReceivingAcceptance
open CategoryTheory AlgebraicGeometry NumberField Finset Module
open Q484.Geometry Q484.Division Q484.Readout
open scoped CategoryTheory.MonObj Classical Fin.CommRing

namespace Q484.Local
set_option maxHeartbeats 2500000

theorem otherAcceptance {K F P : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [Fintype P] [DecidableEq P]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {n N : ℕ} [NeZero N] {x₀ : fieldSource K ⟶ E.total}
    (C : RegularChart E.total x₀ ρ) (Q : fieldRows E.total F)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (recv : Finset (FinitePlace F)) (g : ℕ)
    (incidence : Finset (P → Option (Fin n) → Fin n → ZMod N))
    (H G Hf : ℝ)
    (budget : H + (Fintype.card (Option (Fin n)) : ℝ) * ((Fintype.card P).choose (g+1) : ℝ) * G
      ≤ Hf - Real.log N)
    (cert : ∀ f ∉ incidence, Function.Injective f →
      ∃ (base : FinitePlace F → ℝ) (cost : FinitePlace F → Option (Fin n) → Finset P → ℝ),
        (∀ v, 0 ≤ base v) ∧ (∀ q, coefficientCost q base (fun _ => 0) ≤ H) ∧
        (∀ v j (S : Finset P), S.card = g+1 → 0 ≤ cost v j S) ∧
        (∀ j (S : Finset P), S.card = g+1 → ∀ q : Finset (FinitePlace F),
          ∑ v ∈ q, cost v j S / finrank ℚ F ≤ G) ∧
        ∀ v ∉ recv, ∀ (x : FullGrid (Fin n) N) (j : Option (Fin n)) (S : Finset P),
          S.card = g+1 → ∃ i ∈ S,
          let y := x + gridTorsionEmbed (Fin n) N (f i)
          ∀ (h : chartKeep C Q label y) t,
            v (sectionValue C.U (C.coord t) (gridBlock Q label y j).toMul.left (h j)) ≤
              Real.exp (base v + cost v j S)) :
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
  choose! base cost hb hbudget hc hcost hit using cert
  let weight := fun f => certificateThreshold g (cost f) (base f)
  let factor := fun f (v : FinitePlace F) (y : FullGrid (Fin n) N) (j : Option (Fin n)) =>
    ∀ (h : chartKeep C Q label y) t,
      v (sectionValue C.U (C.coord t) (gridBlock Q label y j).toMul.left (h j)) ≤
        Real.exp (weight f v)
  refine ⟨fun f v y => ∀ j, factor f v y j,?_,?_⟩
  · intro f hf hi
    intro v₀ hv₀ x₀
    refine le_trans ?_ (otherFiber recv g (gridTorsionEmbed (Fin n) N) f (factor f) ?_ v₀ hv₀ x₀)
    · apply card_le_card
      intro a ha
      simp only [mem_filter] at ha ⊢
      exact ha
    intro v hv x j S hS
    obtain ⟨i,hiS,hbound⟩ := hit f hf hi v hv x j S hS
    refine ⟨i,hiS,?_⟩
    intro h t
    refine (hbound h t).trans (Real.exp_le_exp.mpr ?_)
    have nonneg := fun v j S (hs : S ∈ powersetCard (g+1) (univ : Finset P)) =>
      hc f hf hi v j S (mem_powersetCard.mp hs).2
    refine le_trans ?_ (certificateThreshold_factor g (cost f) (base f) nonneg v j)
    exact add_le_add le_rfl (single_le_sum (nonneg v j)
      (mem_powersetCard.mpr ⟨subset_univ S,hS⟩))
  intro f hf hi
  refine ⟨weight f,certificateThreshold_nonneg g (cost f) (base f) (hb f hf hi)
    (fun v j S hs => hc f hf hi v j S (mem_powersetCard.mp hs).2),?_,
    fun _ _ _ hy h j t => hy j h t⟩
  intro q
  exact (certificateBudget g (cost f) (base f) (fun _ => 0) G H (hbudget f hf hi)
    (fun j S hs => hcost f hf hi j S (mem_powersetCard.mp hs).2) q).trans budget

end Q484.Local
