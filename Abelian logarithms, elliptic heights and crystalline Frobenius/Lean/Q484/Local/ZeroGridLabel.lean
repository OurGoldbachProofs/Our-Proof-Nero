import Q484.Readout.WeightedGrid

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Local
open Q484.Geometry Q484.Readout Q484.Arch Q484.Spread Q484.TangentBase Q484.Smooth

variable {I G : Type} [AddCommGroup G] {N : ℕ} [NeZero N]

def zeroGridLabel (x : FullGrid I N) (j : Option I) : I → ZMod N :=
  Option.elim j x.2.1 x.2.2

theorem gridBlockZero (label : (I → ZMod N) →+ G) (x : FullGrid I N) (j : Option I) :
    gridBlock 0 label x j = label (zeroGridLabel x j) := by
  cases j <;> simp [gridBlock, zeroGridLabel, Option.elim]

theorem gridBlockZeroKilled (label : (I → ZMod N) →+ G) (x : FullGrid I N) (j : Option I) :
    N • gridBlock 0 label x j = 0 := by
  have h : N • zeroGridLabel x j = 0 := by
    funext i
    simp [Pi.smul_apply, nsmul_eq_mul]
  rw [gridBlockZero, ← map_nsmul, h, map_zero]

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {n d : ℕ} {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (label : (Fin n → ZMod N) →+ fieldRows E.total L)

theorem chartKeepZero (x : FullGrid (Fin n) N) :
    chartKeep C 0 label x ↔
      ∀ j, (label (zeroGridLabel x j)).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U := by
  simp only [chartKeep, gridBlockZero]

theorem chartKeepZeroFactors (x : FullGrid (Fin n) N) :
    chartKeep C 0 label x ↔
      (label x.2.1).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U ∧
      ∀ i, (label (x.2.2 i)).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U := by
  rw [chartKeepZero]
  exact ⟨fun h => ⟨h none, fun i => h (some i)⟩, fun h j => by
    cases j with
    | none => exact h.1
    | some i => exact h.2 i⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem gridDirectionsZero (c : E.parameters (Fin n)) (good : chartGood c)
    (e : Option (Fin n) → Fin n ↪ Fin d)
    (r : FullGrid (Fin n) N → (L →+* ℂ) → ℝ)
    (z : FullGrid (Fin n) N → (L →+* ℂ) → (Fin d → ℂ) → Unit ⊕ (Option (Fin n) × ρ) → ℂ)
    (hz : gridDirections (E := E) C c good 0 label e r z) :
    letI := (sectionConstants C).toAlgebra
    ∃ D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U),
      SectionDirectionsL (E := E) C c good (fun i => D i) ∧
      (∀ x, ¬chartKeep C 0 label x → ∀ ψ v, (∀ l, ‖v l‖ = 1) → z x ψ v = 0) ∧
      ∀ x (hx : chartKeep C 0 label x) (ψ : L →+* ℂ) (v : Fin d → ℂ) j u, (∀ i, ‖v i‖ = 1) →
        HasSum (fun k => ψ (sectionJet C (fun i => D i) (label (zeroGridLabel x j))
          ((chartKeepZero C label x).mp hx j) (C.coord u) k) *
          ∏ l, ((r x ψ : ℂ) * v (e j l)) ^ k l) (z x ψ v (.inr (j,u))) := by
  letI := (sectionConstants C).toAlgebra
  obtain ⟨D,hD,hbad,hs⟩ := hz
  refine ⟨D,hD,hbad,?_⟩
  intro x hx ψ v j u hv
  simpa only [gridBlockZero] using hs x hx ψ v j u hv

end Q484.Local
