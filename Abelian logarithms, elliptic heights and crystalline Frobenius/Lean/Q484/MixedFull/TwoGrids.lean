import Q484.MixedFull.Sequence
namespace Q484.Mixed
open Q484.CompareFull Q484.Perimeter Q484.Corners Q484.Compression Q484.TraceNext Q484.TraceComplex
open Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Spectral Q484.Smooth Q484.OnePlaceFull
open Q484.OneEquation
open Q484.NodeVary
open Q484.General Q484.Upper Q484.Readout Asymptotics Q484.MovingCompare
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def ComparedGrids {ι : Type} [Fintype ι] [DecidableEq ι] {k d₀ : ℕ}
    (p : ℕ) (m deg : ℕ → ℕ) (h : Fin d₀ → ℂ)
    (K₀ : Matrix (Fin d₀) (Fin d₀) (MvPolynomial ι ℚ))
    (σ : ℚ →+* ℂ) (D : Matrix (Fin d₀) (Fin d₀) ℂ)
    (A : (Fin (k+1) → Fin d₀) → MvPolynomial ι ℚ) : Prop :=
      ∀ (B : Type) [Field B] [NumberField B] [Algebra B ℂ]
        (imag : B), imag^2 = -1 → ∀ (u : ℕ) (z : ℝ), 41 ≤ z →
      ∀ (targets : Set ImageTarget), (∀ T ∈ targets, Q484.Tensor.ProbeTargetData T) →
      (∀ T ∈ targets, T.kirszbraun) → fixedTerminalFlux targets →
      (∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary) →
      ∃ accuracy : ℝ, 0 < accuracy ∧ ∀ (a : ℕ) (E₀ c K₁ C₀ : ℝ),
      2*(2*(z+1)+1) ≤ E₀ → ((2*((k+1)+65):ℕ):ℝ) ≤ c →
      10*c ≤ z → 0 ≤ C₀ →
      ∀ (b₀ cGrid : ℝ), b₀+2 ≤ cGrid → ∃ t : ℝ, 0 < t ∧ ∀ ex : ℕ, ∃ᶠ r in atTop,
        MixedNodeGrid B imag m (fun i => (deg i : ℝ)) (k+1) d₀ p u a E₀ z K₁ C₀ accuracy
          (Fintype.card ι) b₀ cGrid r t (deg r) ∧
        ¬ p ∣ m r ∧
        ∃ S : AddSubgroup ((Fin (k+1) → Fin d₀) → ZMod ((m r)^(k+1))), S.index = m r ∧
          (∀ [NeZero ((m r)^(k+1))] [Fintype S],
            sampledBounds (fun x => ∏ i, h (x i)) (m r) (k+1) ((m r)^(k+1)) S) ∧
          GridTest (k+1) K₀ σ D A (m r) (deg r) ex t S

theorem marked_two_grids (k : ℕ) {d₀ : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ιe : Fin d₀ ≃ Letter ι) (ω : ℂ) (hω : ω ≠ 0) (U : Matrix ι ι ℂ)
    (hU : IsUnit U.det) (v : ι → ℂ) {p : ℕ} (hprime : p.Prime)
    {K : Type} [Field K] [NumberField K] {L₀ : Type} [Field L₀] [CharZero L₀]
    (f : MvPolynomial ι ℚ) (hf : f ≠ 0) (power : ℕ) (hpow : f.totalDegree ≤ power)
    (hk : k+1 = Fintype.card ι * power) (Γ : ι → L₀) (zero : aeval Γ f = 0) (hk2 : 2 ≤ k+1) :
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

      ComparedGrids p m (fun r => Q484.Scales.degree b r (j r)) h K₀ σ D A := by
  intro T h e d b pool K₀ e₀ D σ τ
  obtain ⟨den,L,hden,hL,j,q,hN,hD,sel,scale,small,run⟩ :=
    marked_galois_witness (K := K) k ιe ω hω U hU v hprime f hf power hpow hk Γ zero
  refine ⟨den,L,hden,hL,j,q,hN,hD,sel,scale,small,?_⟩
  intro E _ _ _ _ _ _ _ P F W B _ hcpl ρ action models m
  obtain ⟨A,hA,hw⟩ := run (E := E) B hcpl ρ action models
  refine ⟨A,hA,?_⟩
  unfold ComparedGrids
  intro B' _ _ _ imag himag u z hz targets data ext flux seed
  letI : Fact p.Prime := ⟨hprime⟩
  exact mixed_grid_sequence (M := m) (deg := fun r => Q484.Scales.degree b r (j r)) B' imag himag scale hk2 ιe ω U A h p hw
    u z hz targets data ext flux seed

end Q484.Mixed




