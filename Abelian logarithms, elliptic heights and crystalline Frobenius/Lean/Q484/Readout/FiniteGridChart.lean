import Q484.Readout.FixedLevelTubes
import Q484.Readout.ChartKeep

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase

set_option maxHeartbeats 2800000 in
theorem finiteGridChart {K L : Type} [Field K] [Field L] [Algebra K L] [Finite (L →+* ℂ)]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n N d : ℕ}
    [NeZero N] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (c : E.parameters (Fin n)) (good : chartGood c)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (i : Fin d) (e : Option (Fin n) → Fin n ↪ Fin d)
    (he : ∀ ψ : L →+* ℂ, letI : Algebra K ℂ := (ψ.comp (algebraMap K L)).toAlgebra
      ∃ exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ,
        complexExponential E exp) :
    ∃ r W : ℝ, 0 < r ∧ r ≤ 1 ∧ 2 ≤ W ∧
    ∃ z : FullGrid (Fin n) N → (L →+* ℂ) → (Fin d → ℂ) → Unit ⊕ (Option (Fin n) × ρ) → ℂ,
      (∀ x, ¬chartKeep C Q label x → ∀ ψ v, (∀ l, ‖v l‖ = 1) → z x ψ v = 0) ∧
      (∀ x, chartKeep C Q label x → ∀ ψ v, (∀ l, ‖v l‖ = 1) →
        z x ψ v (.inl ()) = (x.1.val : ℂ) / N + (r : ℂ) * v i) ∧
      (∀ x, chartKeep C Q label x → ∀ ψ v j u, (∀ l, ‖v l‖ = 1) →
        sectionTube C c good ψ (gridBlock Q label x j) (C.coord u)
          (fun l => (r : ℂ) * v (e j l)) (z x ψ v (.inr (j,u)))) ∧
      ∀ x ψ v, (∀ j, ‖v j‖ = 1) → ∀ l, ‖z x ψ v l‖ ≤ W := by
  obtain ⟨r,W,hr,h1,hW,ht⟩ := fixedLevelTubes C c good Q label (chartKeep C Q label)
    (fun _ hx => hx) he
  exact ⟨r,W,hr,h1,hW,gridChartChoice C c good Q label (chartKeep C Q label)
    i e hr.le h1 hW ht⟩

end Q484.Readout

