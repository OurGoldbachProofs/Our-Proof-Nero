import Q484.OneEquation.PadicExclusion
import Q484.CompareFull.LiftGrid
import Q484.OneEquation.GroundReceiver
import Q484.CompareFull.ReceiveGrid
import Q484.MixedFull.GraphTower
import Q484.Upper.Tower
namespace Q484.OneEquation
open Q484.NodeVary
open Q484.General Q484.Upper Q484.Readout Asymptotics Q484.MovingCompare
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

open Q484.CompareFull Q484.Spectral Q484.Perimeter Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Smooth Q484.Corners Q484.Compression
open Q484.Mixed Q484.Division Q484.Geometry NumberField
open scoped CategoryTheory.MonObj
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} (E : VectorExtension A) (T I : Type)
  [Fintype T] [Fintype I] [Nonempty (I ⊕ T)] [DecidableEq I] [DecidableEq T]
  [CharZero L] [IsAlgClosed L] [AlgebraicGeometry.IsIntegral A.variety.left]
  [NumberField K] [IsGalois K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]


set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
open scoped NumberField
open Q484.Signed IsDedekindDomain
theorem lift_exclusion (milne : A.MilneFiniteFlat)
    {c₂ : ℕ} (hc : 0 < c₂) (R : E.points × Additive (T → Kˣ))
    (dense : DenseRange (fun n : ℤ => pointSupport A.variety
      (n • E.project (fieldSource K) R.1).toMul))
    (tors powers : Subgroup Kˣ) (a b₁ : T → Kˣ) (hb : ∀ i, b₁ i ∈ powers)
    (hind : ∀ m : T → ℤ, (∏ i, a i ^ m i) ∈ tors ⊔ powers → m = 0)
    (k₀ : ℕ) (hk₀ : 0 < k₀) (units : R.2.toMul = fun i => (a i / b₁ i) ^ k₀)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (hgood : milneMarkedField (A := A) L (E.project _ R.1) S)
    (hFW : ∀ (M : Type) [Field M] [NumberField M] [Algebra K M] (T : Finset ℕ),
      fwDifferentBound K M T)
    (expE : (I → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (u₀ : I ⊕ T → ℂ)
    (hu₀ : complexProductExp expE u₀ =
      vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ) (vectorMarked E T R))
    (cd : SchemeRemond E T R c₂ L)

    (k : ℕ) {d₀ : ℕ} (index : Fin d₀ ≃ Letter (I ⊕ T))
    (h : Fin d₀ → ℂ) (e : Fin d₀)
    {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] {p b d : ℕ} (hd : d = Fintype.card (Fin (k+1) → (Fin d₀)))
    (he : h e ≠ 0)
    [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    (hbdef : b = 100 * d₀^(k+1) * (k+1))
    {Vars : Type} [Fintype Vars] [DecidableEq Vars]
    (K₀ : Matrix (Fin d₀) (Fin d₀) (MvPolynomial Vars K))
    (e₀ : Fin d₀ → K) (D : Matrix (Fin d₀) (Fin d₀) ℂ)
    (C : ℝ) (s : ℕ)
    (orbit : ∀ z, ∃ u : I ⊕ T → ℂ, direction K₀ e₀ (algebraMap K ℂ) D z =
      ((shearFin index).map (eval₂Hom (Rat.castHom ℂ) u)).mulVec h ∧ ‖u‖ ≤ C*(1+‖z‖)^s)
    (f : MvPolynomial Vars K) (hf : f ≠ 0) (c : (Fin (k+1) → Fin d₀) → ℚ)
    (β : ℂ) (hb' : β ≠ 0)
    (read : ∀ z, continuousRationalFunctional ℂ c (polynomialSample (k+1) K₀ e₀ (algebraMap K ℂ) D z) =
      β * eval₂Hom (algebraMap K ℂ) z f)
    (v₁ v₂ : Vars → ℂ) (hi : LinearIndependent ℂ ![direction K₀ e₀ (algebraMap K ℂ) D v₁, direction K₀ e₀ (algebraMap K ℂ) D v₂])
    (σ : K →ₐ[ℚ] Cp) (point₀ : Vars → Cp) (mem : ∀ i, point₀ i ∈ closure (Set.range σ))
    (hdet : (K₀.map (eval₂Hom σ.toRingHom point₀)).det = 1)
    (zero : eval₂Hom σ.toRingHom point₀ f = 0)
    (imag : K) (himag : imag^2 = -1) (hk : 2 ≤ k+1)
    (ef : ℕ) (z : ℝ) (hz : 41 ≤ z)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, Q484.Tensor.ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (power : ℕ) (E₁ c₁ K₁ C₁ : ℝ)
    (hE₁ : 2*(2*(z+1)+1) ≤ E₁) (hc₁ : ((2*(k+1+65):ℕ):ℝ) ≤ c₁)
    (hzc₁ : 10*c₁ ≤ z) (hC₁ : 0 ≤ C₁)
    (u T₁ A₁ C₂ : ℝ) (hT₁ : 49 ≤ T₁) (hu : 45 ≤ u) (huz : u+3 ≤ z)
    (ηWeight : ℝ) (hηWeight : 0 < ηWeight) (den₀ : ℕ) (hd₀ : 0 < den₀)
    (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (hw₀ : ∀ a ∈ v₀, ‖σ (a : K)‖ < 1) :
    let τ := groundMap p σ
    let Γ := fun i => (⟨point₀ i,mem i⟩ : cmBaseClosure p σ)
    ∃ j q : ℕ → ℕ, Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop ∧
      Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop ∧
      (∀ᶠ r in atTop, Q484.General.DenseSelectedAt (fun _ => e) (fun x => ∏ j, h (x j)) (symmetryForms (Fin d₀) (k+1)) (k+1) p b d r (j r) (q r) (primeWindowSet (window b r (j r)))) ∧
      PaperScale (fun r => sampledIndex (Q484.General.stageSystem (fun x => ∏ i, h (x i))
        (symmetryForms (Fin d₀) (k+1)) d (level b d) (cutoff b) r (j r)) (primeWindowSet (window b r (j r))) (q r))
        (fun r => degree b r (j r)) ∧
      ((fun r => Real.log ((2:ℝ)^Q484.Scales.count b r (j r))) =o[atTop]
        (fun r => Real.log (degree b r (j r) : ℝ))) ∧

    let P := fun r => primeWindowSet (window b r (j r))
    let rows := fun r => Q484.General.stageSystem (fun x => ∏ i, h (x i))
      (symmetryForms (Fin d₀) (k+1)) d (level b d) (cutoff b) r (j r)
    let m := fun r => sampledIndex (rows r) (P r) (q r)
    let N := fun r => (m r)^(k+1)
    let expBound := Fintype.card I ^ 2 + Fintype.card I + 1 + Fintype.card T
    ∃ W : Finset ℕ, (∀ q ∈ W, Nat.Prime q) ∧ ∃ F : ℕ → IntermediateField K L,
    ∃ _nf : ∀ r, NumberField (F r), (∀ r, FiniteDimensional K (F r)) ∧
      (∀ r, Normal K (F r)) ∧ ∃ Q : ∀ r, vectorPoints E T (F r),
    ∃ g : ∀ r, (F r ≃ₐ[K] F r) → (Matrix (Fin d₀) (Fin d₀) (ZMod (N r)))ˣ,
    (∀ᶠ r in atTop, Module.finrank K (F r) ≤ N r ^ expBound ∧
    unramifiedOutside K (F r) (W ∪ (N r).primeFactors) ∧
    (Module.finrank ℚ (F r) : ℝ) + Q484.Division.rootDiscr (F r) ≤
      divisionBoundConstant K W * (N r : ℝ) ^ (expBound + 1) ∧
    N r • Q r = vectorMarked E T R ∧
    vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
      (vectorTower E T (F r) L (Q r)) = complexProductExp expE ((N r : ℂ)⁻¹ • u₀) ∧
    (∀ t : Lˣ, t ^ N r = 1 → ∃ a₀ : (F r)ˣ,
      Units.map (algebraMap (F r) L).toMonoidHom a₀ = t) ∧
    0 < N r ∧ ∀ [NeZero (N r)],
    letI := vectorAction E T (F r)
    ∃ label : (I ⊕ T → ZMod (N r)) →+ vectorPoints E T (F r),
      (∀ w, vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ) (vectorTower E T (F r) L (label w)) =
        periodValue (complexProductExp expE) (N r) w) ∧
      ∃ (hi : Function.Injective label)
        (ho : ∀ y, N r • y = 0 → ∃ w, label w = y)
        (hf : ∀ g : F r ≃ₐ[K] F r, vectorAct E T g (N r • Q r) = N r • Q r),
      ∀ σ₁, g r σ₁ = reindexUnit index (globalLetter label hi ho (Q r) hf σ₁)) ∧
      (∀ r, ∃ ρ : ∀ v, ↥(cmBaseClosure p σ) →+* receiveField (F r) p v₀ v,
        (∀ v, Isometry (ρ v)) ∧ ∀ v a, ρ v (τ a) =
          algebraMap (F r) (receiveField (F r) p v₀ v) (algebraMap K (F r) a)) ∧
      ((∀ᶠ r in atTop, ∀ [NeZero (N r)],
        ModelAt K (F r) (k+1) d₀ (m r) (degree b r (j r):ℝ)
          ef power den₀ E₁ K₁ C₁ u T₁ A₁ C₂ ⊥ (g r) h) →
    ∃ A : (Fin (k+1) → Fin d₀) → MvPolynomial Vars K,
      (fun w => eval₂Hom τ Γ (A w)) = pureCoordinates (k+1) (τ ∘ e₀) ∧
      ∀ bound : ℕ,
      ∃ accuracy : ℝ, 0 < accuracy ∧ ∀ (power : ℕ) (E₀ c₀ K₁ C₀ : ℝ),
      2*(2*(z+1)+1) ≤ E₀ → ((2*(k+1+65):ℕ):ℝ) ≤ c₀ →
      10*c₀ ≤ z → 0 ≤ C₀ →
      ∀ (b₀ cGrid : ℝ), 43 ≤ b₀ → b₀+5 ≤ z → b₀+2 ≤ cGrid →
      ∃ᶠ r in atTop, ¬ p ∣ m r ∧
        ∃ S : AddSubgroup ((Fin (k+1) → Fin d₀) → ZMod ((m r)^(k+1))), S.index = m r ∧
          (∀ [NeZero ((m r)^(k+1))] [Fintype S],
            sampledBounds (fun x => ∏ i, h (x i)) (m r) (k+1) ((m r)^(k+1)) S) ∧
          LiftGrid K m (fun r => Q484.Scales.degree b r (j r)) (k+1) d₀ p ef
            power E₀ K₁ C₀ accuracy Vars (pureCoordinates (k+1) e₀) A bound b₀ cGrid
            (k+1) u T₁ A₁ C₂ r K₀ D S τ Γ v₀) := by
  intro τ Γ
  obtain ⟨j,q,hN,hD,sel,scale,small,rest⟩ :=
    padic_exclusion E T I (p := p) milne hc R dense tors powers a b₁ hb hind k₀ hk₀ units S hS hgood hFW
      expE onto ker u₀ hu₀ cd k index h e hd he hbdef K₀ e₀ D C s orbit f hf c β hb' read
      v₁ v₂ hi σ point₀ mem hdet zero imag himag hk ef z hz targets data ext flux seed power E₁ c₁ K₁ C₁
      hE₁ hc₁ hzc₁ hC₁ u T₁ A₁ C₂ hT₁ hu huz ηWeight hηWeight den₀ hd₀ v₀ hw₀
  refine ⟨j,q,hN,hD,sel,scale,small,?_⟩
  intro P rows m N expBound
  obtain ⟨W,hw,F,nf,hF,hn,Q,g,tower,places,run⟩ := rest
  refine ⟨W,hw,F,nf,hF,hn,Q,g,tower,places,?_⟩
  intro models
  obtain ⟨A,hA,test⟩ := run models
  refine ⟨A,hA,?_⟩
  intro bound
  obtain ⟨accuracy,hpos,applyGrid⟩ := test bound
  refine ⟨accuracy,hpos,?_⟩
  intro pow₂ E₀ c₀ K₂ C₀ hE₀ hc₀ hzc hC₀ b₀ cGrid hb₀ hbz hbc
  have bridge := liftGrid_of_receive (origin := pureCoordinates (k+1) e₀)
    (tensor := A) (gridPower := bound) («ι» := τ) (Γ := Γ) (p := p) (v₀ := v₀)
    scale hk (Fin.pos e) hb₀ ef
  have frequent := applyGrid pow₂ E₀ c₀ K₂ C₀ hE₀ hc₀ hzc hC₀ b₀ cGrid hb₀ hbz hbc
  apply (frequent.and_eventually bridge).mono
  rintro r ⟨⟨hp',S,idx,sample,grid⟩,useGrid⟩
  exact ⟨hp',S,idx,sample,useGrid grid⟩

#print axioms lift_exclusion
end Q484.OneEquation
