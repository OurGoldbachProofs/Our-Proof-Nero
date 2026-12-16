import Q484.Readout.PhysicalCircle

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.TangentBase Q484.Main Q484.FourierCut Q484.Tubes Q484.Spread

set_option maxHeartbeats 7200000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

variable {K L Ω : Type} [Field K] [Field L] [NumberField L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} {n N : ℕ} [NeZero N]

local notation "D" => Fintype.card (Fin 1 × Letter (Fin n))

theorem tubePresentedJet (E : VectorExtension A)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp)
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (hi : Function.Injective label)
    (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
    (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
    (g : L ≃ₐ[K] L)
    {σ : Type} [Fintype σ] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base σ) (c : E.parameters (Fin n)) (good : chartGood c)
    (tube : let t := baseCoordinates ℂ c good
            ∀ (σ : L ≃ₐ[K] L) (x : FullGrid (Fin n) N) (j₀ : Option (Fin n)) (z : Fin n → ℂ),
              restrictPoints E.total (embeddingArrow (conjugateEmbedding K L Ω σ))
                (gridBlock Q label x j₀) + exp (t.symm z) =
              exp (t.symm (gridLog e t u (fullGridPerm label hi ho Q hf σ x) j₀ + z)))
    (v : Fin D → Fin D → ℂ) (i₀ : Fin D) (idx : Option (Fin n) → Fin n ↪ Fin D)
    (rad : FullGrid (Fin n) N → (L →+* ℂ) → ℝ)
    (z : FullGrid (Fin n) N → (L →+* ℂ) → (Fin D → ℂ) → Unit ⊕ (Option (Fin n) × σ) → ℂ)
    (hd : gridDirections (E := E) C c good Q label idx rad z)
    (hr : ∀ x ψ, 0 < rad x ψ)
    (h0 : ∀ x, chartKeep C Q label x → ∀ ψ w, (∀ j, ‖w j‖ = 1) →
      z x ψ w (.inl ()) = (x.1.val : ℂ) / N + (rad x ψ : ℂ) * w i₀)
    (bad : Finset (FullGrid (Fin n) N)) (hk : ∀ x ∉ bad, chartKeep C Q label x)
    {S : Set (Fin D → ℝ)} {eta ρ W : ℝ}
    (heta : 0 < eta) (hρ : 0 < ρ) (hW : 1 ≤ W) (J : ℕ) :
    let t := baseCoordinates ℂ c good
    let τ := (conjugateEmbedding K L Ω g).toRingHom
    let points := fun x => flattenOne n N (fullGridPerm label hi ho Q hf g x)
    (∀ z : Fin D → ℂ, (∑ j, z j • v j)
      (Fintype.equivFin (Fin 1 × Letter (Fin n)) (0, .inl ())) = z i₀) →
    (∀ (z : Fin D → ℂ) j, gridComplexLift e t u (0 : Fin 1) j (∑ i, z i • v i) =
      (fun i => z (idx j i))) →
    generatorBalls (gridGenerators (E := E) exp e t u C) S eta ρ W →
    (∀ x ∉ bad, 3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (points x)) Sᶜ) →
    ∀ (P : MvPolynomial (Unit ⊕ (Option (Fin n) × σ)) L)
      (a : FullGrid (Fin n) N → (Fin D → ℕ) → L),
      (∀ x (ψ : L →+* ℂ) (w : Fin D → ℂ), (∀ j, ‖w j‖ = 1) →
        HasSum (fun k => ψ (a x k) * (rad x ψ : ℂ) ^ (∑ i, k i) * ∏ i, w i ^ k i)
          (MvPolynomial.eval (z x ψ w) (MvPolynomial.map ψ P))) →
      ∀ x ∉ bad, ∀ k : Fin D → ℕ, (∑ i, k i) ≤ J →
        τ (a x k) = holoMultiDeriv v k
          (conjugatePolynomial τ P (gridGenerators (E := E) exp e t u C))
          (fun i => (Q484.FourierCut.gridPoint (points x) i : ℂ)) / ∏ i, ((k i).factorial : ℂ) := by
  intro t τ points h₀ hlift hg hp P a ha x hx k _
  symm
  refine physical_circle_jet exp e u C c good hexp Q label (conjugateEmbedding K L Ω g)
    P v i₀ idx rad z hd x (fullGridPerm label hi ho Q hf g x) (hk x hx) rfl
    (hr x τ) (h0 x (hk x hx) τ) (a x) (ha x τ) heta hρ hW (hp x hx) ?_ h₀ hlift hg k
  intro j
  simpa only [map_zero, add_zero] using
    tube g x j (0 : Fin n → ℂ)

end Q484.Readout

