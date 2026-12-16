import Q484.Readout.TraceGridLetter
import Q484.Readout.CorrectedCharacterJet
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth

open MvPolynomial Matrix Q484.PositiveSection

set_option maxHeartbeats 4500000

theorem markedCharacterLetter {K : Type} [Field K] [NumberField K]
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
        (∀ x ψ v, (∀ j, ‖v j‖ = 1) → ∀ l, ‖z x ψ v l‖ ≤ W) →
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
  obtain ⟨a,b₀,hb₀,hgrid⟩ := traceGridLetter (E := E) C hU c good gen
  refine ⟨a,b₀,hb₀,?_⟩
  intro L _ _ _ N d _ Q label hi ho hf keep hk hm I J r i e z hx hy hzero h0 ht
    Y _ _ τ imagRoot himagRoot V G _ _ _ period exp ker t u H m a₀ δ hper hu P M bits D hd
    B W H₀ err hB hW hP S hj hr hr' herr idx p bad A₀ f b bound hkeep happ hsize budget hnorm hp
  refine hgrid Q label hi ho hf keep hk hm I J r i e z hx hy hzero h0 ht
    τ imagRoot himagRoot P (additiveCorrection δ) M bits D ?_ (H := H₀) (eta := 1)
    hB hW hP (additiveCorrection_norm δ) S hj one_pos hr hr' herr f idx p bad b bound ?_ hp ?_
  · exact le_trans (Nat.add_le_add_left
      (show M * (additiveCorrection (σ := Option (Fin n) × ρ) δ).totalDegree ≤ M by
        simpa using Nat.mul_le_mul_left M (additiveCorrection_degree (σ := Option (Fin n) × ρ) δ)) _) hd
  · intro x hbad v hv
    have hz : ‖eval (z x τ v) (additiveCorrection δ)‖ ≤ ‖δ‖ * W := by
      rw [additiveCorrection, map_mul, eval_C, eval_X, norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_left (bound x τ v hv _) (norm_nonneg _)
    have hpos : 0 ≤ H₀ := by
      by_contra! hh
      exact (not_lt_of_ge ((norm_nonneg _).trans (happ x hbad v hv)))
        (mul_neg_of_neg_of_pos hh (by positivity))
    refine ⟨happ x hbad v hv, le_trans (mul_le_mul_of_nonneg_left hz (by norm_num)) hsize, ?_⟩
    refine le_trans ?_ budget
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz) hpos)
        (mul_le_mul_of_nonneg_left (hnorm x hbad v hv) (by norm_num))) (by positivity))
  · intro x hbad v hv
    exact correctedCharacterJet period exp ker t u H m a₀ δ hper hu i (fun j => e j)
      x r v (z x τ v) (h0 x (hkeep x hbad) τ v hv)

end Q484.Readout
