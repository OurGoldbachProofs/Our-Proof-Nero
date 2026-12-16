import Q484.Readout.WeightedCharacterBound
import Q484.Local.MaximalRow
import Q484.Readout.WeightedCharacter
import Q484.Readout.GridRowHeight
import Q484.Readout.RowRadiusCost
import Q484.Readout.WeightedGrid
import Q484.Readout.RowOrbitLetter
import Q484.Readout.TraceGridLetter
import Q484.Readout.CorrectedCharacterJet
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth

open NumberField Q484.Local MvPolynomial Matrix Q484.PositiveSection

set_option maxHeartbeats 4500000

theorem heightCharacterBound {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n : ℕ}
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ) (hU : IsAffineOpen C.U)
    (c : E.parameters (Fin n)) (good : chartGood c)
    (gen : letI := (sectionConstants C).toAlgebra
           ∀ s : Γ(E.total.left,C.U), ∃ p : MvPolynomial ρ K, MvPolynomial.aeval C.coord p = s) :
    ∃ (a b₀ m₀ : ℕ) (M₁ : ℝ), 0 < b₀ ∧ 1 ≤ M₁ ∧
    ∀ {L : Type} [Field L] [NumberField L] [Algebra K L] {N d : ℕ} [NeZero N]
      (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
      (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
      (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
      (i : Fin d) (e : Option (Fin n) → Fin n ↪ Fin d)
      (r : ℝ) (_ : 0 < r) (_ : r ≤ 1)
      {H : ℝ} (_ : 0 ≤ H)
    (_ : ∀ x (hx : chartKeep C Q label x),
      ∃ (f : FinitePlace L → ℝ) (a : InfinitePlace L → ℝ),
      (∀ v, 0 ≤ f v) ∧ (∀ w, 0 ≤ a w) ∧
      (∀ v : FinitePlace L, ∀ j u,
        v (sectionValue C.U (C.coord u) (gridBlock Q label x j).toMul.left (hx j)) ≤ Real.exp (f v)) ∧
      (∀ w : InfinitePlace L, ∀ j u,
        ‖w.embedding (sectionValue C.U (C.coord u) (gridBlock Q label x j).toMul.left (hx j))‖ ≤ Real.exp (a w)) ∧
      ∀ s, coefficientCost s f a ≤ H * (1 + Real.log N)),
    ∃ (I : FullGrid (Fin n) N → Ideal (𝓞 L)) (weight : FullGrid (Fin n) N → InfinitePlace L → ℝ),
      (∀ x, I x ≠ ⊥) ∧ (∀ x, normalizedLogNorm (I x) ≤ H * (1 + Real.log N) + Real.log N) ∧
      (∀ x, maximalRow C Q label x (I x)) ∧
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
        (P : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) ℂ) (M bits D : ℕ)
        (_ : P.totalDegree + M ≤ D)
        {B W H₀ err : ℝ} (_ : 0 ≤ B) (_ : 1 ≤ W)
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
        (r ≤ 1 / (2 * M₁ * W ^ m₀)) →
        (∀ x ∉ bad, rowHeight C Q label x τ * 2 ^ n ≤ W) →
        (∀ x ∉ bad, chartKeep C Q label x) →
        (∀ x ∉ bad, ∀ v, (∀ j, ‖v j‖ = 1) →
          ‖eval (z x τ v) P - f x v‖ ≤ H₀ * (1 / 2 : ℝ)^M) →
        8 * (‖δ‖ * W) ≤ (M : ℝ) →
        2 / (2 : ℝ) ^ bits * (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) * W ^ D) +
            (H₀ * Real.exp (‖δ‖ * W) + 2 * A₀) * (1 / 2 : ℝ) ^ M ≤ err →
        (∀ x ∉ bad, ∀ v, (∀ j, ‖v j‖ = 1) → ‖f x v‖ ≤ A₀) →
        (∀ y x, ‖shiftedJet S idx p b y x‖ ≤ A₀) →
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
  obtain ⟨a,b₀,m₀,M₁,hb₀,hM₁,hgrid⟩ := weightedCharacterBound C hU c good gen
  refine ⟨a,b₀,m₀,M₁,hb₀,hM₁,?_⟩
  intro L _ _ _ N d _ Q label hi ho hf i e r hr h1 H hH hg
  obtain ⟨I₀,weight,hI₀,hcost₀,hx₀,hy₀,hpos,hbudget,harch⟩ := gridRowHeight C Q label hH hg
  choose I hI hle hmax hx hy using fun x => maximizeRow C Q label x (I₀ x) (hI₀ x) (hx₀ x) (hy₀ x)
  have hcost := fun x => (hle x).trans (hcost₀ x)
  let rad := fun x ψ => rowGridRadius C Q label x ψ r M₁ m₀
  obtain ⟨z,hdirections,hz,h0,ht,hletter⟩ := hgrid Q label hi ho hf i e rad
    (fun x ψ => rowGridRadius_pos C Q label x ψ r M₁ m₀ hr hM₁)
    (fun x ψ => rowGridRadius_le_one C Q label x ψ r M₁ m₀ h1)
    (fun x ψ => rowGridRadius_le_inv C Q label x ψ r M₁ m₀)
  refine ⟨I,weight,hI,hcost,hmax,hpos,hbudget,harch,z,hdirections,hz,h0,ht,?_⟩
  intro J Y _ _ τ imagRoot himagRoot V G _ _ _ period exp ker t u F m a₀ δ hper hu P M bits D hd
    B W H₀ err hB hW hP S hj herr idx p bad A₀ f b hrW hw
  refine hletter I J hx hy r τ imagRoot himagRoot period exp ker t u F m a₀ δ hper hu P M bits D hd
    (H₀ := H₀) (A₀ := A₀) hB hW hP S hj hr h1 herr idx p bad
    (fun g x => rowGridRadius_galois C Q label x τ r M₁ m₀ hi ho hf g) ?_ hw
  intro x hbad
  exact rowGridRadius_eq_of_le C Q label x τ r M₁ m₀ hM₁
    ((le_mul_of_one_le_right (by linarith [two_le_rowHeight C Q label x τ])
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans (hw x hbad)) hrW

end Q484.Readout



