import Q484.Readout.ProjectiveCharacterBound
import Q484.Readout.ProjectiveCharacter
import Q484.Readout.CharacterBounds
import Q484.Readout.HeightCharacter
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth

open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange NumberField Q484.Local MvPolynomial Matrix Q484.PositiveSection

set_option maxHeartbeats 4500000

theorem commonCharacterBound {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n : ℕ}
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ) (hU : IsAffineOpen C.U)
    (c : E.parameters (Fin n)) (good : chartGood c)
    (gen : letI := (sectionConstants C).toAlgebra
           ∀ s : Γ(E.total.left,C.U), ∃ p : MvPolynomial ρ K, MvPolynomial.aeval C.coord p = s)
    {Idx : Type} [Fintype Idx] (f : A.variety.left ⟶ space Idx K) [IsClosedImmersion f]
    (hf₀ : f ≫ projection Idx K = A.variety.hom) (p₀ : Idx)
    (hbase : E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K p₀) = C.U)
    (R : E.points) (hsil : SilvermanHeight (K := K) A) :
    ∃ H : ℝ, 0 ≤ H ∧
    ∃ (a b₀ m₀ : ℕ) (M₁ : ℝ), 0 < b₀ ∧ 1 ≤ M₁ ∧
    ∀ {L : Type} [Field L] [NumberField L] [Algebra K L] {N d : ℕ} [NeZero N]
      (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
      (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
      (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
      (i : Fin d) (e : Option (Fin n) → Fin n ↪ Fin d)
      (r : ℝ) (_ : 0 < r) (_ : r ≤ 1)
      (_ : N • Q = restrictPoints E.total (fieldPointArrow K L) R),
    ∃ (I : FullGrid (Fin n) N → Ideal (𝓞 L)) (weight : FullGrid (Fin n) N → InfinitePlace L → ℝ),
      (∀ x, I x ≠ ⊥) ∧ (∀ x, normalizedLogNorm (I x) ≤ H * (1 + Real.log N) + Real.log N) ∧
      (∀ x, Q484.Local.maximalRow C Q label x (I x)) ∧
      (∀ x w, 0 ≤ weight x w) ∧
      (∀ x, coefficientCost ∅ (fun _ => 0) (weight x) ≤ H * (1 + Real.log N)) ∧
      (∀ x (w : InfinitePlace L), rowHeight C Q label x w.embedding ≤ 2 * Real.exp (weight x w)) ∧
    let rad := fun x ψ => rowGridRadius C Q label x ψ r M₁ m₀
    ∃ z : FullGrid (Fin n) N → (L →+* ℂ) → (Fin d → ℂ) → Unit ⊕ (Option (Fin n) × ρ) → ℂ,
      gridDirections (E := E) C c good Q label e rad z ∧
      (∀ x ψ v, (∀ j, ‖v j‖ = 1) → ∀ l, ‖z x ψ v l‖ ≤ rowHeight C Q label x ψ * 2 ^ n) ∧
      (∀ x, chartKeep C Q label x → ∀ ψ v, (∀ l, ‖v l‖ = 1) →
        z x ψ v (.inl ()) = (x.1.val : ℂ) / N + (rad x ψ : ℂ) * v i) ∧
      (∀ x, chartKeep C Q label x → ∀ (ψ : L →+* ℂ) (v : Fin d → ℂ) j u w, (∀ l, ‖v l‖ = 1) →
        sectionTube C c good ψ (gridBlock Q label x j) (C.coord u)
          (fun l => (rad x ψ : ℂ) * v (e j l)) w → z x ψ v (.inr (j,u)) = w) ∧
      ∀ (J : ℕ),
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
        (M bits D : ℕ) {B W H₀ err : ℝ} (_ : 1 ≤ W)
        (S : Finset (Fin d → ℕ)) (_ : ∀ k ∈ S, (∑ l, k l) ≤ J)
        (_ : 0 ≤ err)
        (idx : Y ≃ FullGrid (Fin n) N × ↥S) (p : Equiv.Perm (FullGrid (Fin n) N))
        (bad : Finset (FullGrid (Fin n) N)),
        let A₀ := Real.exp (2 * ‖δ‖ + ∑ j, ‖characterDirection H δ i (fun j => e j) (Pi.single j 1)‖)
        let f := fun (x : FullGrid (Fin n) N) (v : Fin d → ℂ) =>
          ∏ j, character period exp (m j) (exp (t.symm (gridLog period t u x j)) +
            exp (t.symm (fun l => (r : ℂ) * v (e j l))))
        let b := stationJetCoeff
          (fun x : FullGrid (Fin n) N =>
            Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue a₀ m x).val / N))
          (fun _ => fun j => characterDirection H δ i (fun j => e j) (Pi.single j 1))
        (r ≤ 1 / (2 * M₁ * W ^ m₀)) →
        (∀ x ∉ bad, rowHeight C Q label x τ * 2 ^ n ≤ W) →
        (∀ x ∉ bad, chartKeep C Q label x) →
        (∃ P : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) ℂ, P.totalDegree + M ≤ D ∧
          (∀ v, (∀ j, ‖v j‖ = 1) → ‖eval v P‖ ≤ B) ∧
          ∀ x ∉ bad, ∀ v, (∀ j, ‖v j‖ = 1) →
          ‖eval (z x τ v) P - f x v‖ ≤ H₀ * (1 / 2 : ℝ)^M) →
        8 * (‖δ‖ * W) ≤ (M : ℝ) →
        2 / (2 : ℝ) ^ bits * (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) * W ^ D) +
            (H₀ * Real.exp (‖δ‖ * W) + 2 * A₀) * (1 / 2 : ℝ) ^ M ≤ err →
        ∃ U : Matrix Y Y L,
          jetPresentationBound S idx p (algebraMap K L imagRoot) bits D rad z U (B * Real.exp ‖δ‖ + 2 / (2 : ℝ) ^ bits) ∧
          (∀ y x, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 L)} *
            ((I (p.symm (idx y).1))^D * ((I (p.symm (idx y).1))^a * Ideal.span {(b₀ : 𝓞 L)})^J * factorialIdeal J)) (U y x)) ∧
          (∀ (ψ : L →+* ℂ) y x, ‖ψ (U y x)‖ ≤
            (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) *
              (B * Real.exp ‖δ‖ + 2 / (2 : ℝ) ^ bits)) * ((rowHeight C Q label (p.symm (idx y).1) ψ * 2 ^ n)^D / rad (p.symm (idx y).1) ψ ^ J)) ∧
          ∀ g : L ≃ₐ[K] L, ∃ M₀ E₀ : Matrix Y Y ℂ, U.map (τ.comp g.toRingEquiv.toRingHom) =
            shiftedJet S idx p (fun x => b (fullGridPerm label hi ho Q hf g x)) + M₀ + E₀ ∧
            M₀.rank ≤ bad.card * S.card ∧ ∀ y x, ‖E₀ y x‖ ≤ err / r ^ J := by
  obtain ⟨H,hH,a,b₀,m₀,M₁,hb,hM,hgrid⟩ := projectiveCharacterBound C hU c good gen f hf₀ p₀ hbase R hsil
  refine ⟨H,hH,a,b₀,m₀,M₁,hb,hM,?_⟩
  intro L _ _ _ N d _ Q label hi ho hf i e r hr h1 hQ
  obtain ⟨I,weight,hI,hcost,hmax,hpos,hbudget,harch,z,hdir,hz,h0,ht,hletter⟩ :=
    hgrid Q label hi ho hf i e r hr h1 hQ
  refine ⟨I,weight,hI,hcost,hmax,hpos,hbudget,harch,z,hdir,hz,h0,ht,?_⟩
  intro J Y _ _ τ imagRoot himagRoot V G _ _ _ period exp ker t u H m a₀ δ hper hu M bits D
    B W H₀ err hW S hj herr idx p bad A₀ F b hrW hw hkeep hpoly hsize hbudget'
  obtain ⟨P,hd,hP,happ⟩ := hpoly
  have hB := (norm_nonneg _).trans (hP (fun _ => 1) (fun _ => norm_one))
  obtain ⟨hF,hb'⟩ := characterBounds period exp ker t u H m a₀ δ hper hu i e r hr h1 S idx p
  exact hletter J τ imagRoot himagRoot period exp ker t u H m a₀ δ hper hu P M bits D hd
    hB hW hP S hj herr idx p bad hrW hw hkeep happ hsize hbudget' (fun x _ => hF x) hb'

end Q484.Readout
