import Q484.PositiveSection.ZeroOtherGridJet
import Q484.PositiveSection.ZeroJetFlowArch

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.PositiveSection
open Q484.Readout Q484.Geometry Q484.Local MvPolynomial
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

variable {n l : ℕ} {ρ K : Type} [Field K] [NumberField K] [Fintype ρ]

theorem zeroOtherWBounds (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l)
    (P : Fin n → ρ → MvPolynomial ρ K) :
    ∃ (b : ℕ) (G : ℝ), 0 ≤ G ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      let W := fun a u => MvPolynomial.map (algebraMap K F) (zeroOtherW i e P a u)
      (∀ a u, (W a u).totalDegree ≤ b) ∧
      jointEnvelope (K := F) (fun z => ∃ a u c, (W a u).coeff c = z) G ∧
      ∀ (ψ : F →+* ℂ) a u c, ‖ψ ((W a u).coeff c)‖ ≤ Real.exp G := by
  let d := fun p : Fin l × (Unit ⊕ (Option (Fin n) × ρ)) =>
    (zeroOtherW i e P p.1 p.2).totalDegree
  obtain ⟨H,hH,henv⟩ := zeroJetBaseChange (zeroOtherW i e P)
  obtain ⟨A,hA,harch⟩ := zeroJetBaseChangeArch (zeroOtherW i e P)
  refine ⟨Finset.univ.sup d,max H A,hH.trans (le_max_left _ _),?_⟩
  intro F _ _ _ W
  refine ⟨?_,?_,fun ψ a u c => (harch F ψ a u c).trans (Real.exp_le_exp.mpr (le_max_right _ _))⟩
  · intro a u
    simpa only [W,d,totalDegree,support_map_of_injective _ (algebraMap K F).injective] using
      (Finset.le_sup (f := d) (Finset.mem_univ (a,u)))
  · obtain ⟨f,a,hf,ha,hv,hw,cc⟩ := henv F
    exact ⟨f,a,hf,ha,hv,hw,fun s => (cc s).trans (le_max_left _ _)⟩

theorem zeroOtherWSection {A : AbelianVariety K} {E : VectorExtension A}
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l) :
    letI := (sectionConstants C).toAlgebra
    ∀ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
      (P : Fin n → ρ → MvPolynomial ρ K),
    (∀ a j, aeval C.coord (P a j) = D a (C.coord j)) →
    ∃ (b : ℕ) (G : ℝ), 0 ≤ G ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      let W := fun a u => MvPolynomial.map (algebraMap K F) (zeroOtherW i e P a u)
      (∀ a u, (W a u).totalDegree ≤ b) ∧
      jointEnvelope (K := F) (fun z => ∃ a u c, (W a u).coeff c = z) G ∧
      (∀ (ψ : F →+* ℂ) a u c, ‖ψ ((W a u).coeff c)‖ ≤ Real.exp G) ∧
      ∀ {N : ℕ} [NeZero N] (label : (Fin n → ZMod N) →+ fieldRows E.total F)
        (x : FullGrid (Fin n) N), chartKeep C 0 label x →
        ∀ j, algebraicJet (fun t => zeroWordD W t) (aeval (zeroTupleCoord C label x)) (X j) =
          letterCoordinates C 0 label i e (fun a => D a) x j := by
  letI := (sectionConstants C).toAlgebra
  intro D P hp
  obtain ⟨b,G,hG,H⟩ := zeroOtherWBounds i e P
  refine ⟨b,G,hG,?_⟩
  intro F _ _ _ W
  obtain ⟨hd,hc,ha⟩ := H F
  refine ⟨hd,hc,ha,?_⟩
  intro N _ label x hx
  exact zeroOtherGridJet C label i e D P hp x hx

end Q484.PositiveSection
