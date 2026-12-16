import Q484.Readout.RowOrbitBound
import Q484.Readout.WeightedGrid
import Q484.Readout.RowOrbitLetter
import Q484.Readout.TraceGridLetter
import Q484.Readout.CorrectedCharacterJet
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth

open MvPolynomial Matrix Q484.PositiveSection

set_option maxHeartbeats 4500000

theorem weightedCharacterBound {K : Type} [Field K] [NumberField K]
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
      (rad : FullGrid (Fin n) N → (L →+* ℂ) → ℝ)
      (_ : ∀ x ψ, 0 < rad x ψ) (_ : ∀ x ψ, rad x ψ ≤ 1)
      (_ : ∀ x ψ, rad x ψ ≤ 1 / (2 * (M₁ * rowHeight C Q label x ψ ^ m₀))),
    ∃ z : FullGrid (Fin n) N → (L →+* ℂ) → (Fin d → ℂ) → Unit ⊕ (Option (Fin n) × ρ) → ℂ,
      gridDirections (E := E) C c good Q label e rad z ∧
      (∀ x ψ v, (∀ j, ‖v j‖ = 1) → ∀ l, ‖z x ψ v l‖ ≤ rowHeight C Q label x ψ * 2 ^ n) ∧
      (∀ x, chartKeep C Q label x → ∀ ψ v, (∀ l, ‖v l‖ = 1) →
        z x ψ v (.inl ()) = (x.1.val : ℂ) / N + (rad x ψ : ℂ) * v i) ∧
      (∀ x, chartKeep C Q label x → ∀ (ψ : L →+* ℂ) (v : Fin d → ℂ) j u w, (∀ l, ‖v l‖ = 1) →
        sectionTube C c good ψ (gridBlock Q label x j) (C.coord u)
          (fun l => (rad x ψ : ℂ) * v (e j l)) w → z x ψ v (.inr (j,u)) = w) ∧
      ∀ (I : FullGrid (Fin n) N → Ideal (𝓞 L)) (J : ℕ),
      (∀ x, chartKeep C Q label x → IdealClears (I x) ((x.1.val : L) / N)) →
      (∀ x (hx : chartKeep C Q label x) j u, IdealClears (I x)
        (sectionValue C.U (C.coord u) (gridBlock Q label x j).toMul.left (hx j))) →
      ∀ (r : ℝ),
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
        (_ : 0 < r) (_ : r ≤ 1) (_ : 0 ≤ err)
        (idx : Y ≃ FullGrid (Fin n) N × ↥S) (p : Equiv.Perm (FullGrid (Fin n) N))
        (bad : Finset (FullGrid (Fin n) N)) {A₀ : ℝ},
        let f := fun (x : FullGrid (Fin n) N) (v : Fin d → ℂ) =>
          ∏ j, character period exp (m j) (exp (t.symm (gridLog period t u x j)) +
            exp (t.symm (fun l => (r : ℂ) * v (e j l))))
        let b := stationJetCoeff
          (fun x : FullGrid (Fin n) N =>
            Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue a₀ m x).val / N))
          (fun _ => fun j => characterDirection H δ i (fun j => e j) (Pi.single j 1))
        (∀ g : L ≃ₐ[K] L, ∀ x, rad x (τ.comp g.toRingEquiv.toRingHom) =
          rad (fullGridPerm label hi ho Q hf g x) τ) →
        (∀ x ∉ bad, rad x τ = r) →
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
  obtain ⟨a,b₀,m₀,M₁,hb₀,hM₁,hgrid⟩ := weightedGridDirections C hU c good gen
  refine ⟨a,b₀,m₀,M₁,hb₀,hM₁,?_⟩
  intro L _ _ _ N d _ Q label hi ho hf i e rad hr0 hr1 hrad
  obtain ⟨z,hdirections,bound,h0,ht,hgal,hint⟩ := hgrid Q label hi ho hf i e rad hr0 hr1 hrad
  refine ⟨z,hdirections,bound,h0,ht,?_⟩
  intro I J hx hy r Y _ _ τ imagRoot himagRoot V G _ _ _ period exp ker t u H m a₀ δ hper hu P M bits D hd
    B W H₀ err hB hW hP S hj hr hr' herr idx p bad A₀ f b he hm hw hkeep happ hsize budget hnorm hp
  have hheight (x : FullGrid (Fin n) N) (ψ : L →+* ℂ) : 1 ≤ rowHeight C Q label x ψ * 2 ^ n :=
    one_le_mul_of_one_le_of_one_le (by linarith [two_le_rowHeight C Q label x ψ]) (one_le_pow₀ (by norm_num))
  suffices ∃ U : Matrix Y Y L,
          jetPresentationBound S idx p (algebraMap K L imagRoot) bits D rad z U (B * Real.exp ‖δ‖ + 2 / (2 : ℝ) ^ bits) ∧
    (∀ y x, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 L)} *
      ((I (p.symm (idx y).1))^D * ((I (p.symm (idx y).1))^a * Ideal.span {(b₀ : 𝓞 L)})^J * factorialIdeal J)) (U y x)) ∧
    (∀ (ψ : L →+* ℂ) y x, ‖ψ (U y x)‖ ≤
      (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) *
        (B * Real.exp ‖δ‖ + 2 / (2 : ℝ) ^ bits)) *
        ((rowHeight C Q label (p.symm (idx y).1) ψ * 2 ^ n)^D / rad (p.symm (idx y).1) ψ ^ J)) ∧
    ∀ (ψ : L →+* ℂ) (Φ : Equiv.Perm (FullGrid (Fin n) N)), ψ (algebraMap K L imagRoot) = τ (algebraMap K L imagRoot) →
      (∀ x, rad x ψ = rad (Φ x) τ) →
      (∀ x v, (∀ l, ‖v l‖ = 1) → z x ψ v = z (Φ x) τ v) →
      ∃ L₀ E₀ : Matrix Y Y ℂ, U.map ψ = shiftedJet S idx p (fun x => b (Φ x)) + L₀ + E₀ ∧
        L₀.rank ≤ bad.card * S.card ∧ ∀ y x, ‖E₀ y x‖ ≤ err / r ^ J by
    obtain ⟨U,hshape,hd₁,hs₁,hc⟩ := this
    exact ⟨U,hshape,hd₁,hs₁,fun g => hc _ _ (congrArg τ (g.commutes imagRoot)) (he g) (hgal τ g (he g))⟩
  refine rowOrbitLetterBound τ (algebraMap K L imagRoot) himagRoot P (additiveCorrection δ) M bits D J ?_
    (K := H₀) hB hW hP (additiveCorrection_norm δ) S hj (show (0 : ℝ) < 1 by norm_num) hr hr' herr
    (fun x => z x τ) f (fun _ _ => ((4 * 1 : ℝ) : ℂ))
    (fun x v => (f x v - eval (z x τ v) P) * ((4 * 1 : ℝ) : ℂ)^M) idx p bad ?_ b hp ?_
    I (fun x => (I x)^a * Ideal.span {(b₀ : 𝓞 L)}) rad _ z (hint I J hx hy)
    hheight hr0 hr1 bound hm (fun _ _ _ _ => rfl)
  · exact le_trans (Nat.add_le_add_left
      (show M * (additiveCorrection (σ := Option (Fin n) × ρ) δ).totalDegree ≤ M by
        simpa using Nat.mul_le_mul_left M (additiveCorrection_degree (σ := Option (Fin n) × ρ) δ)) _) hd
  · intro x hbad v hv
    have hz : ‖eval (z x τ v) (additiveCorrection δ)‖ ≤ ‖δ‖ * W := by
      rw [additiveCorrection, map_mul, eval_C, eval_X, norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_left ((bound x τ v hv _).trans (hw x hbad)) (norm_nonneg _)
    have hpos : 0 ≤ H₀ := by
      by_contra! hh
      exact (not_lt_of_ge ((norm_nonneg _).trans (happ x hbad v hv)))
        (mul_neg_of_neg_of_pos hh (by positivity))
    obtain ⟨h₁,h₂,h₃⟩ := directChartError (show (0 : ℝ) < 1 by norm_num) M _ _ (happ x hbad v hv)
    refine ⟨fun j => (bound x τ v hv j).trans (hw x hbad),h₁,h₂,
      le_trans (mul_le_mul_of_nonneg_left hz (by norm_num)) hsize,h₃,?_⟩
    refine le_trans ?_ budget
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz) hpos)
        (mul_le_mul_of_nonneg_left (hnorm x hbad v hv) (by norm_num))) (by positivity))
  · intro x hbad v hv
    exact correctedCharacterJet period exp ker t u H m a₀ δ hper hu i (fun j => e j)
      x r v (z x τ v) (by rw [h0 x (hkeep x hbad) τ v hv, hm x hbad])

end Q484.Readout



