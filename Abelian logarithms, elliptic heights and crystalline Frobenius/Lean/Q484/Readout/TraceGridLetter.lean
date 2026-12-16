import Q484.Readout.ActualGridLetter
import Q484.Readout.DirectChartError
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth

open MvPolynomial

set_option maxHeartbeats 4500000

theorem traceGridLetter {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n : ℕ}
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ) (hU : IsAffineOpen C.U)
    (c : E.parameters (Fin n)) (good : chartGood c)
    (gen : letI := (sectionConstants C).toAlgebra
           ∀ s : Γ(E.total.left,C.U), ∃ p : MvPolynomial ρ K, MvPolynomial.aeval C.coord p = s) :
    ∃ a b₀ : ℕ, 0 < b₀ ∧
    ∀ {L : Type} [Field L] [NumberField L] [Algebra K L] {N d : ℕ} [NeZero N]
      (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
      (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
      (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
      (keep : FullGrid (Fin n) N → Prop)
      (hk : ∀ (g : L ≃ₐ[K] L) x, keep (fullGridPerm label hi ho Q hf g x) ↔ keep x)
      (hm : ∀ x, keep x → ∀ j, (gridBlock Q label x j).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U)
      (I : Ideal (𝓞 L)) (J : ℕ) (r : ℝ) (i : Fin d) (e : Option (Fin n) → Fin n ↪ Fin d)
      (z : FullGrid (Fin n) N → (L →+* ℂ) → (Fin d → ℂ) → Unit ⊕ (Option (Fin n) × ρ) → ℂ),
      (∀ x, keep x → IdealClears I ((x.1.val : L) / N)) →
      (∀ x (hx : keep x) j u, IdealClears I
        (sectionValue C.U (C.coord u) (gridBlock Q label x j).toMul.left (hm x hx j))) →
      (∀ x, ¬keep x → ∀ ψ v, (∀ l, ‖v l‖ = 1) → z x ψ v = 0) →
      (∀ x, keep x → ∀ ψ v, (∀ l, ‖v l‖ = 1) →
        z x ψ v (.inl ()) = (x.1.val : ℂ) / N + (r : ℂ) * v i) →
      (∀ x, keep x → ∀ ψ v j u, (∀ l, ‖v l‖ = 1) →
        sectionTube C c good ψ (gridBlock Q label x j) (C.coord u)
          (fun l => (r : ℂ) * v (e j l)) (z x ψ v (.inr (j,u)))) →
      ∀ {Y : Type} [Fintype Y] [DecidableEq Y]
        (τ : L →+* ℂ) (imagRoot : K) (_ : τ (algebraMap K L imagRoot) = Complex.I)
        (P Z : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) ℂ) (M bits D : ℕ)
        (_ : P.totalDegree + M * Z.totalDegree ≤ D)
        {B R W eta H err : ℝ} (_ : 0 ≤ B) (_ : 1 ≤ W)
        (_ : ∀ v, (∀ j, ‖v j‖ = 1) → ‖eval v P‖ ≤ B)
        (_ : ∀ v, (∀ j, ‖v j‖ = 1) → ‖eval v Z‖ ≤ R)
        (S : Finset (Fin d → ℕ)) (_ : ∀ k ∈ S, (∑ l, k l) ≤ J)
        (_ : 0 < eta) (_ : 0 < r) (_ : r ≤ 1) (_ : 0 ≤ err)
        (f : FullGrid (Fin n) N → (Fin d → ℂ) → ℂ)
        (idx : Y ≃ FullGrid (Fin n) N × ↥S) (p : Equiv.Perm (FullGrid (Fin n) N))
        (bad : Finset (FullGrid (Fin n) N))
        (b : FullGrid (Fin n) N → (Fin d → ℕ) → ℂ) {A₀ : ℝ},
        (∀ x ψ v, (∀ j, ‖v j‖ = 1) → ∀ l, ‖z x ψ v l‖ ≤ W) →
        (∀ x ∉ bad, ∀ v, (∀ j, ‖v j‖ = 1) →
          ‖eval (z x τ v) P - f x v‖ ≤ H * (1 / 2 : ℝ)^M ∧
          8 * ‖eval (z x τ v) Z‖ ≤ (M : ℝ) ∧

          2 / (2 : ℝ) ^ bits * (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) * W ^ D) +
            (H * Real.exp ‖eval (z x τ v) Z‖ + 2 * ‖f x v‖) * (1 / 2 : ℝ) ^ M ≤ err) →
        (∀ y x, ‖shiftedJet S idx p b y x‖ ≤ A₀) →
        (∀ x ∉ bad, ∀ v, (∀ j, ‖v j‖ = 1) →
          HasSum (fun k => b x k * (r : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
            (f x v * Complex.exp (eval (z x τ v) Z))) →
        ∃ U : Matrix Y Y L,
          (∀ y x, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 L)} *
            (I^D * (I^a * Ideal.span {(b₀ : 𝓞 L)})^J * factorialIdeal J)) (U y x)) ∧
          (∀ (ψ : L →+* ℂ) y x, ‖ψ (U y x)‖ ≤
            (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) *
              (B * Real.exp R + 2 / (2 : ℝ) ^ bits)) * (W^D / r^J)) ∧
          ∀ g : L ≃ₐ[K] L, ∃ M₀ E₀ : Matrix Y Y ℂ, U.map (τ.comp g.toRingEquiv.toRingHom) =
            shiftedJet S idx p (fun x => b (fullGridPerm label hi ho Q hf g x)) + M₀ + E₀ ∧
            M₀.rank ≤ bad.card * S.card ∧ ∀ y x, ‖E₀ y x‖ ≤ err / r ^ J := by
  obtain ⟨a,b₀,hb₀,hgrid⟩ := actualGridLetter (E := E) C hU c good gen
  refine ⟨a,b₀,hb₀,?_⟩
  intro L _ _ _ N d _ Q label hi ho hf keep hk hm I J r i e z hx hy hzero h0 ht
    Y _ _ τ imagRoot himagRoot P Z M bits D hd B R W eta H err hB hW hP hZ S hj heta hr hr' herr f idx p bad
    b A₀ bound hg hp hb
  refine hgrid Q label hi ho hf keep hk hm I J r i e z hx hy hzero h0 ht
    τ imagRoot himagRoot P Z M bits D hd (H := H) hB hW hP hZ S hj heta hr hr' herr
    f (fun _ _ => ((4 * eta : ℝ) : ℂ))
    (fun x v => (f x v - eval (z x τ v) P) * ((4 * eta : ℝ) : ℂ)^M) idx p bad b bound ?_ hp hb
  intro x hbad v hv
  obtain ⟨herr,hz,hbudget⟩ := hg x hbad v hv
  obtain ⟨h1,h2,h3⟩ := directChartError heta M _ _ herr
  exact ⟨h1,h2,hz,h3,hbudget⟩

end Q484.Readout

