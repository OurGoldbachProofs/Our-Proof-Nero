import Q484.Readout.NodePresented
import Q484.Readout.NodeField
import Q484.Readout.NodeKeep
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical Topology
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.TangentBase Q484.Main Q484.FourierCut Q484.Tubes Q484.Smooth Q484.Local
open MvPolynomial
set_option maxHeartbeats 8500000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false

variable {K F : Type} [Field K] [Algebra K ℂ] [Field F] [Algebra K F]
    {V : AbelianVariety K} {E : VectorExtension V} {σ : Type} [Fintype σ] {n N : ℕ} [NeZero N]
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
local notation "D" => Fintype.card (Fin 1 × Letter (Fin n))
local notation "h₀" => (flattenShift n)
local notation "i₀" => (Equiv.symm (flattenShift n) (Sum.inl ()))
local notation "Σ₀" => Unit ⊕ (Option (Fin n) × σ)

open Q484.PositiveSection
local notation "G₀" => Multiplicative (FullGrid (Fin n) N)
theorem nodePresentedField (hexp : complexExponential E exp)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (hΔ : ∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
      ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
        sectionValue C.U (Δ i s) y.toMul.left hy)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (ψ : F →ₐ[K] ℂ) (q : MvPolynomial Σ₀ F)
    (P : Fin n → σ → MvPolynomial σ K)
    (hP : letI := (sectionConstants C).toAlgebra
          ∀ i j, aeval C.coord (P i j) = Δ i (C.coord j))
    (u : Fin n → F) (A J : ℕ) (perm : Equiv.Perm (FullGrid (Fin n) N))
    (bad : Finset (FullGrid (Fin n) N))
    (hk : ∀ x ∉ bad, ∀ a, (exp (t.symm (gridLog e t 0 x a))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U)
    (hy : ∀ x, (perm x).1 = x.1)
    (hp : ∀ x j, restrictPoints E.total (embeddingArrow ψ) (gridBlock 0 label x j) =
      exp (t.symm (gridLog e t 0 (perm x) j)))
    {S : Set (Fin D → ℝ)} {eta ρ W K₁ : ℝ} (heta : 0 < eta) (hρ : 0 ≤ ρ) (hW : 1 ≤ W)
    (hg : generatorBalls (gridGenerators (E := E) exp e t 0 C) S eta ρ W)
    (hx : ∀ y ∉ bad, 3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N y)) Sᶜ)
    {L H b : ℕ}
    (hret : ∀ (p : MvPolynomial Σ₀ F) (τ : F →+* ℂ) (J₁ : ℕ), J₁ ≤ J →
      (∑ a ∈ p.support, ‖τ (p.coeff a)‖) * W^p.totalDegree ≤ (2 : ℝ)^H →
      ∀ v : Fin D → Fin D → ℂ, (∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ K₁) →
        retainedJets S eta L H b J₁ v (conjugatePolynomial τ p (gridGenerators (E := E) exp e t 0 C)))
    {B M R : ℝ} {d Q : ℕ} (hB : 0 ≤ B)
    (hM : ∀ i j, simplexMass (MvPolynomial.map ψ.toRingHom (nodeField P i j)) ≤ B)
    (hD : ∀ i j, (nodeField (F := F) P i j).totalDegree ≤ d)
    (hq : simplexMass (MvPolynomial.map ψ.toRingHom q) ≤ M) (hQ : q.totalDegree ≤ Q)
    (hR : 1 ≤ R) (hu : ∀ i, ‖ψ (u i)‖ ≤ R)
    (hm : ((discIndices n A).card : ℝ) * (R^A *
        ((1 + (n : ℝ) * (Fintype.card (Σ₀) * B * ((Q : ℝ) + d)))^A * M)) *
          W^(A + (Q + A*d)) ≤ (2:ℝ)^H)
    (hv : ∀ i, (∑ j, ‖symbolDirections (shiftBasisMatrix h₀ e t (t.symm (ψ ∘ u))) i j‖) *
        (2 * Real.pi) ≤ K₁) :
    let a := discLetter h₀ C label i₀ (Readout.shiftBlock h₀) Δ q A J
    let order := fun x : JetIndex D J × G₀ => (x.2.toAdd, (globalJetOrder G₀ D J x).2)
    let Z := (((polyGridJet (jetIndices D J) a).map zeroSpecialize).map (eval u)).submatrix order order
    let v := symbolDirections (shiftBasisMatrix h₀ e t (t.symm (ψ ∘ u)))
    ∃ (p : (Fin D → ℂ) → ℂ) (coeff : G₀ → (Fin D → ℕ) → F),
      Z = shiftedJet (jetIndices D J) (globalJetOrder G₀ D J) 1 coeff ∧
      retainedJets S eta L H b J v p ∧
      ∀ g : G₀, perm g.toAdd ∉ bad → ∀ i : Fin D → ℕ, (∑ j, i j) ≤ J →
        ψ (coeff g i) = holoMultiDeriv v i p
          (fun j => (Q484.FourierCut.gridPoint (flattenOne n N (perm g.toAdd)) j : ℂ)) /
            ∏ j, ((i j).factorial : ℂ) := by
  have hkeep : ∀ x, perm x ∉ bad → chartKeep C 0 label x :=
    fun x hx => nodeKeep C label ψ x _ (hp x) (hk _ hx)
  exact nodePresented exp e t C hexp Δ hΔ label ψ q _
    (nodeTaylor_of_field C hexp t Δ hΔ P hP ψ q) u A J perm bad hkeep hy hp
    heta hρ hW hg hx hret
    ((nodeField_mass P q ψ.toRingHom A u hB hM hD hq hQ hW hR hu).trans hm) hv

end Q484.Readout
