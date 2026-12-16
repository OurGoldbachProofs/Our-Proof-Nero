import Q484.OneEquation.GaloisWitness
import Q484.MixedFull.PeriodPair
import Q484.MixedFull.ReadFin
import Q484.MixedFull.ShearFin
import Q484.MixedFull.JetFin
namespace Q484.Mixed
open Q484.OneEquation
open Q484.NodeVary
open Q484.General Q484.Upper Q484.Readout Asymptotics Q484.MovingCompare
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

theorem marked_galois_witness (k : ℕ) {d₀ : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ιe : Fin d₀ ≃ Letter ι) (ω : ℂ) (hω : ω ≠ 0) (U : Matrix ι ι ℂ)
    (hU : IsUnit U.det) (v : ι → ℂ) {p : ℕ} (hprime : p.Prime)
    {K : Type} [Field K] [NumberField K] {L₀ : Type} [Field L₀] [CharZero L₀]
    (f : MvPolynomial ι ℚ) (hf : f ≠ 0) (power : ℕ) (hpow : f.totalDegree ≤ power)
    (hk : k+1 = Fintype.card ι * power) (Γ : ι → L₀) (zero : aeval Γ f = 0) :
    let T := shearFin ιe
    let h := periodVector ω U v ∘ ιe
    let e := ιe.symm (.inl ())
    let d := Fintype.card (Fin (k+1) → Fin d₀)
    let b := 100 * d₀^(k+1) * (k+1)
    let pool := fun r j => primeWindowSet (window b r j)
    let K₀ := jetFin ιe
    let e₀ := jetDirection ι ℚ ∘ ιe
    let D := (periodDiagonal ω U).submatrix ιe ιe
    let σ := algebraMap ℚ ℂ
    let τ := algebraMap ℚ L₀
    ∃ (den : ℕ) (L : Matrix (Fin d₀) (Fin d₀) (MvPolynomial ι ℤ)), 0 < den ∧
      (∀ x y, MvPolynomial.map (Int.castRingHom ℚ) (L x y) = den • T x y) ∧
    ∃ j q : ℕ → ℕ, Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop ∧
      Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop ∧
      (∀ᶠ r in atTop, Q484.General.DenseSelectedAt (fun _ => e) (fun x => ∏ j, h (x j)) (symmetryForms (Fin d₀) (k+1)) (k+1) p b d r (j r) (q r) (pool r (j r))) ∧
      PaperScale (fun r => sampledIndex (Q484.General.stageSystem (fun x => ∏ i, h (x i))
        (symmetryForms (Fin d₀) (k+1)) d (level b d) (cutoff b) r (j r)) (pool r (j r)) (q r))
        (fun r => degree b r (j r)) ∧
      ((fun r => Real.log ((2:ℝ)^Q484.Scales.count b r (j r))) =o[atTop]
        (fun r => Real.log (degree b r (j r) : ℝ))) ∧
    ∀ {E : ℕ → Type} [∀ r, Field (E r)] [∀ r, NumberField (E r)]
    [∀ r, Algebra K (E r)] [∀ r, IsScalarTower ℚ K (E r)]
    [∀ r, FiniteDimensional K (E r)] [∀ r, IsGalois K (E r)]
    [∀ r, Fintype (E r ≃ₐ[K] E r)],
    let P := fun r => pool r (j r)

    let F := fun r => Q484.General.stageSystem (fun x => ∏ i, h (x i)) (symmetryForms (Fin d₀) (k+1)) d (level b d) (cutoff b) r (j r)

    let W := fun r (p : ↥(P r)) => reducedEquationLattice p.val (F r)
    ∀ (B : ∀ r, ∀ p : ↥(P r), Submodule (ZMod p.val) ((Fin (k+1) → (Fin d₀)) → ZMod p.val))
      [∀ r, ∀ p : ↥(P r), Fintype (B r p →ₗ[ZMod p.val] W r p)]
      (hcpl : ∀ r, ∀ p : ↥(P r), IsCompl (W r p) (B r p))
      (ρ : ∀ r, ∀ p : ↥(P r), (E r ≃ₐ[K] E r) →*
        (((Fin (k+1) → (Fin d₀)) → ZMod p.val) ≃ₗ[ZMod p.val] ((Fin (k+1) → (Fin d₀)) → ZMod p.val))),
      (∀ u : ι → ℤ, ∀ᶠ r in atTop, ∀ p : ↥(P r),
        ((L.map (eval u)).det : ZMod p.val) ≠ 0 →
        ∃ (g : (E r ≃ₐ[K] E r)) (M : Matrix (Fin d₀) (Fin d₀) (ZMod p.val)) (c : ZMod p.val),
          (L.map (eval u)).map (Int.castRingHom (ZMod p.val)) = c • M ∧
          ∀ v, ρ r p g v = (tensorMatrix (k+1) M).mulVec v) →
      (let m := fun r => sampledIndex (F r) (P r) (q r)
       let N := fun r => (m r)^(k+1)
       ∀ᶠ r in atTop, ∀ [NeZero (N r)] (haux : q r ∣ N r)
        (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        ∃ g : (E r ≃ₐ[K] E r) → (Matrix (Fin d₀) (Fin d₀) (ZMod (N r)))ˣ,
          (∀ γ l v, residueMap (Fin (k+1) → Fin d₀) (hdv l)
            (Q484.Tensor.tensorRelabel (k+1) (g γ) v) =
              ρ r l γ (residueMap (Fin (k+1) → Fin d₀) (hdv l) v)) ∧
          let S := samplingSubgroup (fun _ => e) (P r) haux hdv
            (fun l => pulledGraph (hcpl r l) (z l))
          ((univ.filter (fun γ : (E r ≃ₐ[K] E r) => γ ≠ 1 ∧ moving (m := m r) S g h
            (degree b r (j r) : ℝ) (1/2) γ)).card : ℝ) <
            (degree b r (j r) : ℝ)^(-exponent d₀ (k+1)) * (Module.finrank ℚ (E r) : ℝ)) →
    let m := fun r => sampledIndex (F r) (P r) (q r)
    ∃ A : (Fin (k+1) → Fin d₀) → MvPolynomial ι ℚ,
      (fun w => eval₂Hom τ Γ (A w)) = pureCoordinates (k+1) (τ ∘ e₀) ∧
      ∀ (B : ℕ) (t : ℝ), ∃ᶠ r in atTop, ¬ p ∣ m r ∧
        ∃ S : AddSubgroup ((Fin (k+1) → Fin d₀) → ZMod ((m r)^(k+1))), S.index = m r ∧
          (∀ [NeZero ((m r)^(k+1))] [Fintype S],
            sampledBounds (fun x => ∏ i, h (x i)) (m r) (k+1) ((m r)^(k+1)) S) ∧
          GridTest (k+1) K₀ σ D A (m r) (Q484.Scales.degree b r (j r)) B t S := by
  intro T h e d b pool K₀ e₀ D σ τ
  have he : h e ≠ 0 := by
    simpa only [h, e, Function.comp_apply, Equiv.apply_symm_apply] using
      (show periodVector ω U v (.inl ()) ≠ 0 from hω)
  obtain ⟨C,_,growth⟩ := periodVector_orbit_growth ω hω U v
  have orbit : ∀ z, ∃ u : ι → ℂ, direction K₀ e₀ σ D z =
      (T.map (eval₂Hom (Rat.castHom ℂ) u)).mulVec h ∧ ‖u‖ ≤ (C:ℝ)*(1+‖z‖)^C := by
    intro z
    obtain ⟨u,hu,hbound⟩ := growth z
    refine ⟨u,?_,hbound⟩
    unfold K₀ e₀ σ D T h
    rw [jetFin_direction, shearFin_mulVec, hu]
  obtain ⟨c,hc⟩ := sample_readout_fin ιe f power hpow ω U hk
  have read : ∀ z, continuousRationalFunctional ℂ c (polynomialSample (k+1) K₀ e₀ σ D z) =
      U.det ^ power * eval₂Hom σ z f := by
    intro z
    change continuousRationalFunctional ℂ c (pureCoordinates (k+1) (direction K₀ e₀ σ D z)) = _
    unfold K₀ e₀ σ D
    rw [jetFin_direction]
    exact hc z
  have hi : LinearIndependent ℂ ![direction K₀ e₀ σ D 0, direction K₀ e₀ σ D 1] := by
    unfold K₀ e₀ σ D
    rw [jetFin_direction, jetFin_direction]
    exact period_pair_fin ιe hω hU zero_ne_one
  have supply : ∀ᶠ r in atTop, ∀ j < d, pool r j ⊆ primeWindowSet (window b r j) ∧
      (1:ℝ) * ((primeWindowSet (window b r j)).card : ℝ) ≤ ((pool r j).card : ℝ) :=
    Eventually.of_forall fun _ _ _ => ⟨Finset.Subset.refl _, by rw [one_mul]⟩
  exact galois_witness (K := K) (d := d) (b := b) k T h (shearFin_det ιe) e rfl he
    hprime pool (δ := 1) zero_lt_one le_rfl supply rfl K₀ e₀ σ D C C orbit f hf c _
    (pow_ne_zero power hU.ne_zero) read 0 1 hi τ Γ (jetFin_det ιe τ Γ) zero

end Q484.Mixed

