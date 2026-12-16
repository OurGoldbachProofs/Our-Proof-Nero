import Q484.AddChange.LayerProduct
import Q484.AddChange.SectionArch
import Q484.AddChange.SectionIdeal

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical NumberField
namespace Q484.AddChange
open Q484.Geometry Q484.Readout Q484.Smooth Q484.Mixed Q484.Spread Q484.TangentBase
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false

theorem sectionProduct {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n : ℕ}
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ) :
    letI := (sectionConstants C).toAlgebra
    ∀ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
      (F : Fin n → ρ → MvPolynomial ρ K)
      (_ : ∀ i j, MvPolynomial.aeval C.coord (F i j) = D i (C.coord j)),
    ∃ (a b m : ℕ) (M : ℝ), 0 < b ∧ 1 ≤ M ∧
    ∀ {L X : Type} [Field L] [NumberField L] [Algebra K L]
      (y : X → fieldRows E.total L)
      (hy : ∀ x, (y x).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U)
      (I : Ideal (𝓞 L)) (ψ : L →+* ℂ) {H : ℝ}, 0 ≤ H →
      (∀ x u, IdealClears I (sectionValue C.U (C.coord u) (y x).toMul.left (hy x))) →
      (∀ x u, ‖ψ (sectionValue C.U (C.coord u) (y x).toMul.left (hy x))‖ ≤ Real.exp H) →
      ∀ (d J N : ℕ), 0 < N → ∀ (s : Finset X) (u : X → ρ) (j k : X → ℕ)
        (e : X → Fin n →₀ ℕ), (∀ x ∈ s, j x ≤ N) → s.card ≤ d → (∑ x ∈ s, k x) ≤ J →
      let z := ∏ x ∈ s, (layerPolynomial
        (sectionJet C (fun i => D i) (y x) (hy x) (C.coord (u x))) ((j x : L) / N) (k x)).coeff (e x)
      IdealClears (I ^ d * ((I ^ a * Ideal.span {(b : 𝓞 L)}) * Ideal.span {(N : 𝓞 L)}) ^ J *
        factorialIdeal J) z ∧ ‖ψ z‖ ≤ Real.exp (d * H + J * (Real.log M + m * H)) := by
  letI := (sectionConstants C).toAlgebra
  intro D F hF
  obtain ⟨a,b,hb,hf⟩ := section_ideal (E := E) C D F hF
  obtain ⟨m,M,hM,ha⟩ := sectionArch (E := E) C D F hF
  refine ⟨a,b,m,M,hb,hM,?_⟩
  intro L X _ _ _ y hy I ψ H hH hI hw d J N hN s u j k e hj hd hk
  refine layerProduct (fun x => sectionJet C (fun i => D i) (y x) (hy x) (C.coord (u x)))
    I (I ^ a * Ideal.span {(b : 𝓞 L)}) ψ hH
    (add_nonneg (Real.log_nonneg hM) (mul_nonneg (Nat.cast_nonneg m) hH))
    d J N hN ?_ ?_ s j k e hj hd hk
  · intro x h _ l hl
    simpa [letterIdeal] using hf (y x) (hy x) I (hI x) h (u x) l hl
  · intro x h _ l hl
    refine (ha (y x) (hy x) ψ hH (hw x) h (u x) l hl).trans_eq ?_
    exact congrArg Real.exp (by ring)

end Q484.AddChange
