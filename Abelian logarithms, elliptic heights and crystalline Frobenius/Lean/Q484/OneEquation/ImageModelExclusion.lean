import Q484.CompareFull.ImageGrid
import Q484.OneEquation.PolyShiftExclusion
import Q484.MixedFull.GraphShift
namespace Q484.OneEquation
open Q484.NodeVary
open Q484.General Q484.Upper Q484.Readout Asymptotics Q484.MovingCompare
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

open Q484.CompareFull Q484.Spectral Q484.Perimeter Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Smooth Q484.Corners Q484.Compression
theorem image_model_exclusion (k : ℕ) {d₀ : ℕ} {θ : Type} [Fintype θ] [DecidableEq θ]
    (T : Matrix (Fin d₀) (Fin d₀) (MvPolynomial θ ℚ)) (h : Fin d₀ → ℂ)
    (hT : T.det ≠ 0) (e : Fin d₀)
    {p b d : ℕ} (hd : d = Fintype.card (Fin (k+1) → (Fin d₀)))
    (he : h e ≠ 0)
    (hprime : p.Prime)
    (pool : ℕ → ℕ → Finset ℕ) [∀ r j, ∀ p : ↥(pool r j), Fact p.val.Prime]
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : ∀ᶠ r in atTop, ∀ j < d, pool r j ⊆ primeWindowSet (window b r j) ∧
      δ * ((primeWindowSet (window b r j)).card : ℝ) ≤ ((pool r j).card : ℝ))
    (hbdef : b = 100 * d₀^(k+1) * (k+1)) {K : Type} [Field K] [NumberField K]
    {ι F₀ L₀ : Type} [Field F₀] [NumberField F₀] [Algebra F₀ ℂ] [Field L₀] [Fintype ι] [DecidableEq ι]
    (K₀ : Matrix (Fin d₀) (Fin d₀) (MvPolynomial ι F₀))
    (e₀ : Fin d₀ → F₀) (D : Matrix (Fin d₀) (Fin d₀) ℂ)
    (C : ℝ) (s : ℕ)
    (orbit : ∀ z, ∃ u : θ → ℂ, direction K₀ e₀ (algebraMap F₀ ℂ) D z =
      (T.map (eval₂Hom (Rat.castHom ℂ) u)).mulVec h ∧ ‖u‖ ≤ C*(1+‖z‖)^s)
    (f : MvPolynomial ι F₀) (hf : f ≠ 0) (c : (Fin (k+1) → Fin d₀) → ℚ)
    (β : ℂ) (hb' : β ≠ 0)
    (read : ∀ z, continuousRationalFunctional ℂ c (polynomialSample (k+1) K₀ e₀ (algebraMap F₀ ℂ) D z) =
      β * eval₂Hom (algebraMap F₀ ℂ) z f)
    (v₁ v₂ : ι → ℂ) (hi : LinearIndependent ℂ ![direction K₀ e₀ (algebraMap F₀ ℂ) D v₁, direction K₀ e₀ (algebraMap F₀ ℂ) D v₂])
    (τ : F₀ →+* L₀) (Γ : ι → L₀) (hdet : (K₀.map (eval₂Hom τ Γ)).det = 1)
    (zero : eval₂Hom τ Γ f = 0)
    (imag : F₀) (himag : imag^2 = -1) (hk : 2 ≤ k+1)
    (ef : ℕ) (z : ℝ) (hz : 41 ≤ z)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, Q484.Tensor.ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (power : ℕ) (E₁ c₁ K₁ C₁ : ℝ)
    (hE₁ : 2*(2*(z+1)+1) ≤ E₁) (hc₁ : ((2*(k+1+65):ℕ):ℝ) ≤ c₁)
    (hzc₁ : 10*c₁ ≤ z) (hC₁ : 0 ≤ C₁)
    (u T₁ A₁ C₂ : ℝ) (hT₁ : 49 ≤ T₁) (hu : 45 ≤ u) (huz : u+3 ≤ z)
    (ηWeight : ℝ) (hηWeight : 0 ≤ ηWeight) (den₀ : ℕ) (hd₀ : 0 < den₀) :
    ∃ (den : ℕ) (L : Matrix (Fin d₀) (Fin d₀) (MvPolynomial θ ℤ)), 0 < den ∧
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

    ∀ (ρ : ∀ r, ∀ p : ↥(P r), (E r ≃ₐ[K] E r) →*
        (((Fin (k+1) → (Fin d₀)) → ZMod p.val) ≃ₗ[ZMod p.val] ((Fin (k+1) → (Fin d₀)) → ZMod p.val))),
      (∀ u : θ → ℤ, ∀ᶠ r in atTop, ∀ p : ↥(P r),
        ((L.map (eval u)).det : ZMod p.val) ≠ 0 →
        ∃ (g : (E r ≃ₐ[K] E r)) (M : Matrix (Fin d₀) (Fin d₀) (ZMod p.val)) (c : ZMod p.val),
          (L.map (eval u)).map (Int.castRingHom (ZMod p.val)) = c • M ∧
          ∀ v, ρ r p g v = (tensorMatrix (k+1) M).mulVec v) →
    let m := fun r => sampledIndex (F r) (P r) (q r)
    let N := fun r => (m r)^(k+1)
    ∀ (g : ∀ r, (E r ≃ₐ[K] E r) → (Matrix (Fin d₀) (Fin d₀) (ZMod (N r)))ˣ),
      (∀ᶠ r in atTop, ∀ [NeZero (N r)] (hdv : ∀ l : ↥(P r), l.val ∣ N r), ∀ γ l v,
          residueMap (Fin (k+1) → Fin d₀) (hdv l)
            (Q484.Tensor.tensorRelabel (k+1) (g r γ) v) =
              ρ r l γ (residueMap (Fin (k+1) → Fin d₀) (hdv l) v)) →
      (∀ᶠ r in atTop, ∀ [NeZero (N r)],
        ModelAt K (E r) (k+1) d₀ (m r) (degree b r (j r):ℝ)
          ef power den₀ E₁ K₁ C₁ u T₁ A₁ C₂ ⊥ (g r) h) →
    ∃ A : (Fin (k+1) → Fin d₀) → MvPolynomial ι F₀,
      (fun w => eval₂Hom τ Γ (A w)) = pureCoordinates (k+1) (τ ∘ e₀) ∧
      ∀ bound : ℕ,
      ∃ accuracy : ℝ, 0 < accuracy ∧ ∀ (power : ℕ) (E₀ c₀ K₁ C₀ : ℝ),
      2*(2*(z+1)+1) ≤ E₀ → ((2*(k+1+65):ℕ):ℝ) ≤ c₀ →
      10*c₀ ≤ z → 0 ≤ C₀ →
      ∀ (b₀ cGrid : ℝ), b₀+2 ≤ cGrid →
      ∃ᶠ r in atTop, ¬ p ∣ m r ∧
        ∃ S : AddSubgroup ((Fin (k+1) → Fin d₀) → ZMod ((m r)^(k+1))), S.index = m r ∧
          (∀ [NeZero ((m r)^(k+1))] [Fintype S],
            sampledBounds (fun x => ∏ i, h (x i)) (m r) (k+1) ((m r)^(k+1)) S) ∧
          ImageGrid F₀ imag m (fun r => Q484.Scales.degree b r (j r)) (k+1) d₀ p ef
            power E₀ z K₁ C₀ ηWeight accuracy ι (pureCoordinates (k+1) e₀) A bound b₀ cGrid
            (k+1) u T₁ A₁ C₂ r K₀ D S := by
  letI : Fact p.Prime := ⟨hprime⟩
  obtain ⟨den,L,hden,hL,j,q,hN,hD,sel,scale,small,run⟩ :=
    galois_witness (K := K) k T h hT e hd he hprime pool hδ hδ1 hp hbdef K₀ e₀
      (algebraMap F₀ ℂ) D C s orbit f hf c β hb' read v₁ v₂ hi τ Γ hdet zero
  refine ⟨den,L,hden,hL,j,q,hN,hD,sel,scale,small,?_⟩
  intro E _ _ _ _ _ _ _ P F ρ action m N g comm models
  let W := fun r (p : ↥(P r)) => reducedEquationLattice p.val (F r)
  choose B hB using fun r (l : ↥(P r)) => Submodule.exists_isCompl (W r l)
  letI : ∀ r, ∀ l : ↥(P r), Fintype (B r l →ₗ[ZMod l.val] W r l) :=
    fun r l => by
      letI : NeZero l.val := ⟨(Fact.out : l.val.Prime).ne_zero⟩
      letI : Finite (B r l →ₗ[ZMod l.val] W r l) :=
        Finite.of_injective (fun f : B r l →ₗ[ZMod l.val] W r l => ⇑f)
          (fun _ _ he => LinearMap.ext (congrFun he))
      exact Fintype.ofFinite _
  have shifts := Q484.Mixed.graph_shifts (K := K) (E := E) (P := P) (j := j) (q := q)
    sel scale hk hd₀ ef power E₁ K₁ C₁ u T₁ A₁ C₂ hu B hB ρ g comm models
  have count := graph_moving (K := K) (E := E) (P := P) (j := j) (q := q) sel scale hk ef z hz
    targets data ext flux seed power E₁ c₁ K₁ C₁ hE₁ hc₁ hzc₁ hC₁ (u+1) T₁ A₁ C₂ hT₁ (by linarith) (by linarith)
    B hB ρ shifts
  obtain ⟨A,hA,test⟩ := run (E := E) B hB ρ action count
  refine ⟨A,hA,?_⟩
  intro bound
  obtain ⟨accuracy,hpos,applyGrid⟩ := imageGridComparison F₀ imag himag scale.m_top scale.D_top
    scale.log_R scale.log_D hk (Fin.pos e) p ef z ηWeight hz hηWeight targets data ext flux seed
    ι (pureCoordinates (k+1) e₀) A bound (k+1) u T₁ A₁ C₂ hT₁ hu huz
  refine ⟨accuracy,hpos,?_⟩
  intro pow₂ E₀ c₀ K₂ C₀ hE₀ hc₀ hzc hC₀ b₀ cGrid hbc
  obtain ⟨t,_,exclude⟩ := applyGrid pow₂ E₀ c₀ K₂ C₀ hE₀ hc₀ hzc hC₀ b₀ cGrid hbc
  apply ((test bound t).and_eventually exclude).mono
  rintro r ⟨⟨hp',S,idx,sample,grid⟩,excluded⟩
  exact ⟨hp',S,idx,sample,excluded K₀ D S grid⟩

#print axioms image_model_exclusion
end Q484.OneEquation
