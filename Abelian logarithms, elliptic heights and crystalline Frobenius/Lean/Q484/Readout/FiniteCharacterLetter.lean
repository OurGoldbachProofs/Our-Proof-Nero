import Q484.Readout.MarkedCharacterLetter
import Q484.Readout.FiniteGridChart
import Q484.Readout.ChartGridDen
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Readout
open Q484.TangentBase Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth

open MvPolynomial Matrix Q484.PositiveSection

set_option maxHeartbeats 4500000

theorem finiteCharacterLetter {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n : ℕ}
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ) (hU : IsAffineOpen C.U)
    (c : E.parameters (Fin n)) (good : chartGood c)
    (gen : letI := (sectionConstants C).toAlgebra
           ∀ s : Γ(E.total.left,C.U), ∃ p : MvPolynomial ρ K, MvPolynomial.aeval C.coord p = s) :
    ∃ a b₀ : ℕ, 0 < b₀ ∧
    ∀ {L : Type} [Field L] [NumberField L] [Finite (L →+* ℂ)] [Algebra K L] {N d : ℕ} [NeZero N]
      (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
      (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
      (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
      (I₀ : Ideal (𝓞 L)) (_ : I₀ ≠ ⊥)
      (_ : ∀ x (hx : chartKeep C Q label x) j u, IdealClears I₀
        (sectionValue C.U (C.coord u) (gridBlock Q label x j).toMul.left (hx j)))
      (J : ℕ) (i : Fin d) (e : Option (Fin n) → Fin n ↪ Fin d)
    (he : ∀ ψ : L →+* ℂ, letI : Algebra K ℂ := (ψ.comp (algebraMap K L)).toAlgebra
      ∃ exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ,
        complexExponential E exp),
    let I := I₀ * Ideal.span {(N : 𝓞 L)}
    let keep := chartKeep C Q label
    I ≠ ⊥ ∧
    ∃ r W : ℝ, 0 < r ∧ r ≤ 1 ∧ 2 ≤ W ∧
    ∃ z : FullGrid (Fin n) N → (L →+* ℂ) → (Fin d → ℂ) → Unit ⊕ (Option (Fin n) × ρ) → ℂ,
      (∀ x, ¬chartKeep C Q label x → ∀ ψ v, (∀ l, ‖v l‖ = 1) → z x ψ v = 0) ∧
      (∀ x, chartKeep C Q label x → ∀ ψ v, (∀ l, ‖v l‖ = 1) →
        z x ψ v (.inl ()) = (x.1.val : ℂ) / N + (r : ℂ) * v i) ∧
      (∀ x, chartKeep C Q label x → ∀ ψ v j u, (∀ l, ‖v l‖ = 1) →
        sectionTube C c good ψ (gridBlock Q label x j) (C.coord u)
          (fun l => (r : ℂ) * v (e j l)) (z x ψ v (.inr (j,u)))) ∧
      (∀ x ψ v, (∀ j, ‖v j‖ = 1) → ∀ l, ‖z x ψ v l‖ ≤ W) ∧
      ∀ {Y : Type} [Fintype Y] [DecidableEq Y]
        (τ : L →+* ℂ) (imagRoot : K) (_ : τ (algebraMap K L imagRoot) = Complex.I)
        {V G : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup G]
        (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (exp : V →+ G)
        (ker : ∀ z : Fin n → ℂ, exp (period z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
        (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (u : V)
        (H : Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ)
        (m : Option (Fin n) → Fin n → ℤ) (a₀ : ℤ) (δ : ℂ)
        (_ : ∀ j y, H j (periodMatrix period t *ᵥ y) =
          2 * Real.pi * Complex.I * ∑ i, (m j i : ℂ) * y i)
        (_ : H none (t u) = 2 * Real.pi * Complex.I * a₀ + δ)
        (P : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) ℂ) (M bits D : ℕ)
        (_ : P.totalDegree + M ≤ D)
        {B H₀ err : ℝ} (_ : 0 ≤ B)
        (_ : ∀ v, (∀ j, ‖v j‖ = 1) → ‖eval v P‖ ≤ B)
        (S : Finset (Fin d → ℕ)) (_ : ∀ k ∈ S, (∑ l, k l) ≤ J)
        (_ : 0 ≤ err)
        (idx : Y ≃ FullGrid (Fin n) N × ↥S) (p : Equiv.Perm (FullGrid (Fin n) N))
        (bad : Finset (FullGrid (Fin n) N)) {A₀ : ℝ},
        let f := fun (x : FullGrid (Fin n) N) (v : Fin d → ℂ) =>
          ∏ j, character period exp (m j) (exp (t.symm (gridLog period t u x j)) +
            exp (t.symm (fun l => (r : ℂ) * v (e j l))))
        let b := stationJetCoeff
          (fun x : FullGrid (Fin n) N =>
            Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue a₀ m x).val / N))
          (fun _ => fun j => characterDirection H δ i (fun j => e j) (Pi.single j 1))

        (∀ x ∉ bad, keep x) →
        (∀ x ∉ bad, ∀ v, (∀ j, ‖v j‖ = 1) →
          ‖eval (z x τ v) P - f x v‖ ≤ H₀ * (1 / 2 : ℝ)^M) →
        8 * (‖δ‖ * W) ≤ (M : ℝ) →
        2 / (2 : ℝ) ^ bits * (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) * W ^ D) +
            (H₀ * Real.exp (‖δ‖ * W) + 2 * A₀) * (1 / 2 : ℝ) ^ M ≤ err →
        (∀ x ∉ bad, ∀ v, (∀ j, ‖v j‖ = 1) → ‖f x v‖ ≤ A₀) →
        (∀ y x, ‖shiftedJet S idx p b y x‖ ≤ A₀) →
        ∃ U : Matrix Y Y L,
          (∀ y x, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 L)} *
            (I^D * (I^a * Ideal.span {(b₀ : 𝓞 L)})^J * factorialIdeal J)) (U y x)) ∧
          (∀ (ψ : L →+* ℂ) y x, ‖ψ (U y x)‖ ≤
            (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) *
              (B * Real.exp ‖δ‖ + 2 / (2 : ℝ) ^ bits)) * (W^D / r^J)) ∧
          ∀ g : L ≃ₐ[K] L, ∃ M₀ E₀ : Matrix Y Y ℂ, U.map (τ.comp g.toRingEquiv.toRingHom) =
            shiftedJet S idx p (fun x => b (fullGridPerm label hi ho Q hf g x)) + M₀ + E₀ ∧
            M₀.rank ≤ bad.card * S.card ∧ ∀ y x, ‖E₀ y x‖ ≤ err / r ^ J := by
  obtain ⟨a,b₀,hb₀,hgrid⟩ := markedCharacterLetter (E := E) C hU c good gen
  refine ⟨a,b₀,hb₀,?_⟩
  intro L _ _ _ _ N d _ Q label hi ho hf I₀ hi₀ hy J i e he I keep
  obtain ⟨hne,hx,hy₁⟩ := chartGridDen C Q label I₀ hi₀ hy
  obtain ⟨r,W,hr,h1,hW,z,hzero,h0,ht,bound⟩ := finiteGridChart C c good Q label i e he
  refine ⟨hne,r,W,hr,h1,hW,z,hzero,h0,ht,bound,?_⟩
  intro Y _ _ τ imagRoot himagRoot V G _ _ _ period exp ker t u H m a₀ δ hper hu P M bits D hd
    B H₀ err hB hP S hj herr idx p bad A₀
  exact hgrid Q label hi ho hf keep (chartKeep_fullGridPerm C Q label hi ho hf)
    (fun _ hx => hx) I J r i e z hx hy₁ hzero h0 ht τ imagRoot himagRoot period exp ker t u H
    m a₀ δ hper hu P M bits D hd (H₀ := H₀) (A₀ := A₀) hB (by linarith : 1 ≤ W)
    hP S hj hr h1 herr idx p bad bound

end Q484.Readout

