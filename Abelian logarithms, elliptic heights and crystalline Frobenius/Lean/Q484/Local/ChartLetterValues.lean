import Q484.Main.ChartLetters
import Q484.Local.LetterNorm
import Q484.Local.TestedLetterTrace
import Q484.Local.LocalLetterCost
import Q484.Local.GoodRowValue
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Local
open Q484.Main Q484.Division Q484.Mixed IsDedekindDomain
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth Q484.Readout
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange NumberField Q484.Local MvPolynomial Matrix Q484.PositiveSection
attribute [local instance] VectorExtension.ambientTopology
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

theorem chartLetterValues {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n : ℕ}
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (c : E.parameters (Fin n)) (good : chartGood c) (R : E.points) (control : characterControl C c good R)
    (pPrime : ℕ) [Fact pPrime.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(pPrime : ℤ)})] :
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
        (Hlin : Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ)
        (m : Option (Fin n) → Fin n → ℤ) (a₀ : ℤ) (δ : ℂ)
        (_ : ∀ j y, Hlin j (periodMatrix period t *ᵥ y) =
          2 * Real.pi * Complex.I * ∑ i, (m j i : ℂ) * y i)
        (_ : Hlin none (t u) = 2 * Real.pi * Complex.I * a₀ + δ)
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
          (fun _ => fun j => characterDirection Hlin δ i (fun j => e j) (Pi.single j 1))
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
          jetPresentation S idx p (algebraMap K L imagRoot) bits D rad z U ∧
          (∀ y x, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 L)} *
            ((I (p.symm (idx y).1))^D * ((I (p.symm (idx y).1))^a * Ideal.span {(b₀ : 𝓞 L)})^J * factorialIdeal J)) (U y x)) ∧
          (∀ (w : ↥(primesOverFinset place (𝓞 L))) y x,
            ‖algebraMap L (receiveField L pPrime place w) (U y x)‖ ≤
              ‖((letterIdeal (I (p.symm (idx y).1)) bits D a b₀ J).absNorm : ℚ_[pPrime])‖⁻¹) ∧
          (∀ {L' : Type} [NormedField L'] [IsAlgClosed L'] [IsUltrametricDist L'] [Algebra K L']
            [FiniteDimensional K L], ‖(pPrime : L')‖ = (pPrime : ℝ)⁻¹ →
            place = markedPlace (algebraMap K L') → ∀ (T : Matrix Y Y L) (R₀ : ℝ), 0 ≤ R₀ →
            (∀ w y x, ‖((letterIdeal (I (p.symm (idx y).1)) bits D a b₀ J).absNorm : ℚ_[pPrime])‖⁻¹ *
              ‖algebraMap L (receiveField L pPrime place w) (T x y)‖ ≤ R₀) →
            ‖algebraMap K L' (Algebra.trace K L (U * T).trace)‖ ≤ R₀) ∧
          (∃ f₀ : FullGrid (Fin n) N → FinitePlace L → ℝ, (∀ x w, 0 ≤ f₀ x w) ∧
            (∀ x s, coefficientCost s (f₀ x) (fun _ => 0) ≤
              bits * Real.log 2 + (D + (a : ℝ) * J) * (H * (1 + Real.log N) + Real.log N) +
              J * Real.log (b₀ : ℝ) + J * Real.log (J : ℝ)) ∧
            ∀ (v : ↥(primesOverFinset place (𝓞 L))) y x,
              let w := vPrime (NeZero.ne place) v
              ‖algebraMap L (receiveField L pPrime place v) (U y x)‖ ≤
                Real.exp (f₀ (p.symm (idx y).1) (FinitePlace.mk w) /
                  (ballWeight pPrime w * (Module.finrank ℚ L : ℝ)))) ∧
          (¬pPrime ∣ N → ∀ (e₀ : ℕ) (w : ↥(primesOverFinset place (𝓞 L))) y,
            (∀ (hx : chartKeep C Q label (p.symm (idx y).1)) j u,
              ‖algebraMap L (receiveField L pPrime place w)
                (sectionValue C.U (C.coord u) (gridBlock Q label (p.symm (idx y).1) j).toMul.left
                  (hx j))‖ ≤ (pPrime : ℝ)^e₀) →
            ∀ x, ‖algebraMap L (receiveField L pPrime place w) (U y x)‖ ≤
              ((pPrime : ℝ)^e₀)^D * ((((pPrime : ℝ)^e₀)^a * b₀)^J * J.factorial) * 2^bits) ∧
          (∀ (ψ : L →+* ℂ) y x, ‖ψ (U y x)‖ ≤
            (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) *
              (B * Real.exp ‖δ‖ + 2 / (2 : ℝ) ^ bits)) * ((rowHeight C Q label (p.symm (idx y).1) ψ * 2 ^ n)^D / rad (p.symm (idx y).1) ψ ^ J)) ∧
          ∀ g : L ≃ₐ[K] L, ∃ M₀ E₀ : Matrix Y Y ℂ, U.map (τ.comp g.toRingEquiv.toRingHom) =
            shiftedJet S idx p (fun x => b (fullGridPerm label hi ho Q hf g x)) + M₀ + E₀ ∧
            M₀.rank ≤ bad.card * S.card ∧ ∀ y x, ‖E₀ y x‖ ≤ err / r ^ J := by
  obtain ⟨H,hH,a,b₀,m₀,M₁,hb,hM,h⟩ := control
  refine ⟨H,hH,a,b₀,m₀,M₁,hb,hM,?_⟩
  intro L _ _ _ N d _ Q label hi ho hf i e r hr hr' hR
  obtain ⟨I,weight,hI,hiCost,hmax,hw,hwcost,height,rest⟩ := h Q label hi ho hf i e r hr hr' hR
  refine ⟨I,weight,hI,hiCost,hmax,hw,hwcost,height,?_⟩
  intro rad
  obtain ⟨z,hz,hbnd,htime,hsec,tail⟩ := rest
  refine ⟨z,hz,hbnd,htime,hsec,?_⟩
  intro J Y _ _ τ imagRoot himag V G _ _ _ period exp ker t u H' m a₀ δ hH' hu P M bits D hD B W H₀ err hB hW hP S hS herr idx p bad A₀ f b hr₁ hw₁ hk happ hδ hsmall hf₁ hb₁
  obtain ⟨U,hu₁,hclear,harch,hconj⟩ := tail J τ imagRoot himag period exp ker t u H' m a₀ δ hH' hu P M bits D hD hB hW hP S hS herr idx p bad hr₁ hw₁ hk happ hδ hsmall hf₁ hb₁
  let cost := fun y => ‖((letterIdeal (I (p.symm (idx y).1)) bits D a b₀ J).absNorm : ℚ_[pPrime])‖⁻¹
  have hv : ∀ w y x, ‖algebraMap L (receiveField L pPrime place w) (U y x)‖ ≤ cost y := by
    intro w y x
    have hn := (letterIdeal_bounds (hI (p.symm (idx y).1)) le_rfl bits D a b₀ J hb).1
    exact receive_denominator pPrime place w (hclear y x) _ (mt Ideal.absNorm_eq_zero_iff.mp hn) (Ideal.absNorm_mem _)
  obtain ⟨f₀,hf₀,hcost,sharp⟩ := localLetterCost pPrime place I hI _ hiCost bits D a b₀ J hb
  refine ⟨U,hu₁,hclear,hv,?_,⟨f₀,hf₀,hcost,fun v y x =>
    sharp v (p.symm (idx y).1) (U y x) (hclear y x)⟩,?_,harch,hconj⟩
  · intro L' _ _ _ _ _ hn heq T R₀ hR₀ ht
    exact testedLetterTrace pPrime hn place heq U T (fun _ => cost) R₀ hR₀ hv ht
  · intro hn e₀ w y hy x
    exact goodRowValue C Q label pPrime place w hn e₀ _ _ (hmax (p.symm (idx y).1))
      hy hb (hclear y x)

end Q484.Local
