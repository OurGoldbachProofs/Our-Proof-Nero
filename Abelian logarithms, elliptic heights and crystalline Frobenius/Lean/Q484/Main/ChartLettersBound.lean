import Q484.Readout.ProjectiveCharacterBound
import Q484.Main.ChartMark
import Q484.Projection.GGKComparison

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Main
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth Q484.Readout
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange NumberField Q484.Local MvPolynomial Matrix Q484.PositiveSection
attribute [local instance] VectorExtension.ambientTopology
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

/-- A single choice of envelopes and radii works for every character at a
level. The coefficient matrices are algebraic over the division field and
are tested at all its embeddings, including the distinguished one. -/
def characterControlBound {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n : ℕ}
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (c : E.parameters (Fin n)) (good : chartGood c) (R : E.points) : Prop :=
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
          jetPresentationBound S idx p (algebraMap K L imagRoot) bits D rad z U
            (B * Real.exp ‖δ‖ + 2 / (2 : ℝ) ^ bits) ∧
          (∀ y x, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 L)} *
            ((I (p.symm (idx y).1))^D * ((I (p.symm (idx y).1))^a * Ideal.span {(b₀ : 𝓞 L)})^J * factorialIdeal J)) (U y x)) ∧
          (∀ (ψ : L →+* ℂ) y x, ‖ψ (U y x)‖ ≤
            (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) *
              (B * Real.exp ‖δ‖ + 2 / (2 : ℝ) ^ bits)) * ((rowHeight C Q label (p.symm (idx y).1) ψ * 2 ^ n)^D / rad (p.symm (idx y).1) ψ ^ J)) ∧
          ∀ g : L ≃ₐ[K] L, ∃ M₀ E₀ : Matrix Y Y ℂ, U.map (τ.comp g.toRingEquiv.toRingHom) =
            shiftedJet S idx p (fun x => b (fullGridPerm label hi ho Q hf g x)) + M₀ + E₀ ∧
            M₀.rank ≤ bad.card * S.card ∧ ∀ y x, ‖E₀ y x‖ ≤ err / r ^ J

theorem chart_lettersBound {K L : Type} [Field K] [NumberField K]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    {Ω : Type} [Field Ω] [CharZero Ω] [Algebra K Ω] {p : ℕ}
    {A : AbelianVariety K} {E : VectorExtension A} {n : ℕ}
    {e : (Fin n → L) → E.ambientPoints L} {l : E.points →+ (Fin n → L)}
    (c : E.parameters (Fin n)) (good : chartGood c)
    (h : receivingChart Ω p E e l) (hg : GGKComparison (K := K) A) :
    ∃ B : ℝ, 0 < B ∧ ∀ W ∈ 𝓝 (0 : Fin n → L),
      ∃ (P : E.points) (g : MvPolynomial (Fin n) ℚ),
        DenseRange (fun m : ℤ => pointSupport A.variety
          (m • E.project (fieldSource K) P).toMul) ∧
        g ≠ 0 ∧ aeval (l P) g = 0 ∧
        e (l P) = restrictPoints E.total (fieldPointArrow K L) P ∧
        (∀ t : L, ‖t‖ ≤ 1 → t • l P ∈ W) ∧
        (∀ N : ℕ, ¬ p ∣ N →
          N • e ((N : L)⁻¹ • l P) = restrictPoints E.total (fieldPointArrow K L) P ∧
          ∀ j : ℕ, e (((j : L) / (N : L)) • l P) = j • e ((N : L)⁻¹ • l P)) ∧
        ∃ (J : Type) (_ : Fintype J) (r : ℤ) (C : RegularChart E.total (r • P).toMul J),
          IsAffineOpen C.U ∧
          (letI := (sectionConstants C).toAlgebra
           ∀ s : Γ(E.total.left,C.U), ∃ q : MvPolynomial J K, aeval C.coord q = s) ∧
          uniformReceiving (Ω := Ω) E e (l P) C.U C.coord B p P ∧
          characterControlBound C c good P := by
  obtain ⟨I,_,f,i,closed,hf,J,_,Z,Y,hZ,haff,_,B,hB,select⟩ := chart_mark h
  refine ⟨B,hB,?_⟩
  intro W hW
  obtain ⟨P,g,hd,hg₀,hzero,hp,small,div,_,r,C,hU,_,gen,recv⟩ := select W hW
  have aff : IsAffineOpen C.U := hU.symm ▸ haff
  refine ⟨P,g,hd,hg₀,hzero,hp,small,div,J,inferInstance,r,C,aff,gen,recv,?_⟩
  exact projectiveCharacterBound C aff c good gen f hf i (hZ.trans hU.symm) P (silvermanHeight_of_ggk hg)

end Q484.Main
