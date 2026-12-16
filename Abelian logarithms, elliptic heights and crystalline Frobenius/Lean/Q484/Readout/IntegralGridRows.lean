import Q484.Readout.IntegralSectionProduct
import Q484.Readout.TubeGalois

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth

abbrev RowTests (L : Type) [Field L] (d : ℕ) :=
  (L →+* ℂ) × {v : Fin d → ℂ // ∀ i, ‖v i‖ = 1}

set_option maxHeartbeats 4500000

theorem integralGridRows {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n : ℕ}
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ) (hU : IsAffineOpen C.U)
    (c : E.parameters (Fin n)) (good : chartGood c)
    (gen : letI := (sectionConstants C).toAlgebra
           ∀ s : Γ(E.total.left,C.U), ∃ p : MvPolynomial ρ K, MvPolynomial.aeval C.coord p = s) :
    ∃ a b : ℕ, 0 < b ∧
    ∀ {L : Type} [Field L] [NumberField L] [Algebra K L] {N d : ℕ} [NeZero N]
      (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
      (keep : FullGrid (Fin n) N → Prop)
      (hm : ∀ x, keep x → ∀ j, (gridBlock Q label x j).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U)
      (I : FullGrid (Fin n) N → Ideal (𝓞 L)) (J : ℕ) (r : FullGrid (Fin n) N → (L →+* ℂ) → ℝ) (i : Fin d) (e : Option (Fin n) → Fin n ↪ Fin d)
      (z : FullGrid (Fin n) N → (L →+* ℂ) → (Fin d → ℂ) → Unit ⊕ (Option (Fin n) × ρ) → ℂ),
      (∀ x, keep x → IdealClears (I x) ((x.1.val : L) / N)) →
      (∀ x (hx : keep x) j u, IdealClears (I x)
        (sectionValue C.U (C.coord u) (gridBlock Q label x j).toMul.left (hm x hx j))) →
      (∀ x, ¬keep x → ∀ ψ v, (∀ l, ‖v l‖ = 1) → z x ψ v = 0) →
      (∀ x, keep x → ∀ ψ v, (∀ l, ‖v l‖ = 1) →
        z x ψ v (.inl ()) = (x.1.val : ℂ) / N + (r x ψ : ℂ) * v i) →
      (∀ x, keep x → ∀ ψ v j u, (∀ l, ‖v l‖ = 1) →
        sectionTube C c good ψ (gridBlock Q label x j) (C.coord u)
          (fun l => (r x ψ : ℂ) * v (e j l)) (z x ψ v (.inr (j,u)))) →
      (∀ x u, IntegralSeries (fun t : RowTests L d => t.1)
        (fun t l => (r x t.1 : ℂ) * t.2.val l) (I x) ((I x) ^ a * Ideal.span {(b : 𝓞 L)}) J 1
        (fun t => z x t.1 t.2.val u)) := by
  obtain ⟨a,b,hb,H⟩ := integralSectionProduct (E := E) C hU c good gen
  refine ⟨a,b,hb,?_⟩
  intro L _ _ _ N d _ Q label keep hm I J r i e z hx hy hzero h0 ht

  · intro x u
    by_cases h : keep x
    · refine H (fun t : RowTests L d => t.1) (fun t l => (r x t.1 : ℂ) * t.2.val l)
        (I x) J i e _ (hx x h) (gridBlock Q label x) (hm x h) (fun t => z x t.1 t.2.val)
        ?_ ?_ (hy x h) u
      · intro t
        simpa only [map_div₀, map_natCast] using h0 x h t.1 t.2.val t.2.property
      · exact fun t j l => ht x h t.1 t.2.val j l t.2.property
    · refine ⟨fun _ => 0, ?_, ?_⟩
      · intro k _ a _
        exact ⟨0, by simp⟩
      · intro t
        simp only [hzero x h t.1 t.2.val t.2.property, Pi.zero_apply, map_zero, zero_mul]
        exact hasSum_zero

end Q484.Readout

