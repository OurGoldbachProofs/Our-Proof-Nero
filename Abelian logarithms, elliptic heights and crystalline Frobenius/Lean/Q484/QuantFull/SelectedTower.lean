import Q484.QuantFull.SelectedReceive
import Q484.QuantFull.MovingGraphTower
import Q484.QuantFull.MovingReceiver
import Q484.QuantFull.StoppedModuli
import Q484.MixedFull.SelectedTower
import Q484.HeightGrid.OrbitUnramified
import Q484.MixedFull.DenseModuli
namespace Q484.QuantTheta
open Q484.Mixed
open Q484.Division NumberField
open Q484.Main Q484.Geometry Q484.Readout Q484.Scales Q484.Stopping CategoryTheory Filter
open scoped CategoryTheory.MonObj

open Q484.CompareFull Q484.OnePlaceFull
open Q484.Main Q484.TraceNext
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384


open Q484.Stopping Q484.OneEquation
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} (E : VectorExtension A) (T I : Type)
  [Fintype T] [Fintype I] [Nonempty (I ⊕ T)] [DecidableEq I] [DecidableEq T]
  [CharZero L] [IsAlgClosed L] [AlgebraicGeometry.IsIntegral A.variety.left]
  [NumberField K] [IsGalois K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
theorem selectedTowerComparison (milne : A.MilneFiniteFlat)
    {c₂ : ℕ} (hc : 0 < c₂) (R : E.points × Additive (T → Kˣ))
    (dense : DenseRange (fun n : ℤ => pointSupport A.variety
      (n • E.project (fieldSource K) R.1).toMul))
    (tors powers : Subgroup Kˣ) (a b₂ : T → Kˣ) (hb : ∀ i, b₂ i ∈ powers)
    (hind : ∀ m : T → ℤ, (∏ i, a i ^ m i) ∈ tors ⊔ powers → m = 0)
    (k₀ : ℕ) (hk : 0 < k₀) (units : R.2.toMul = fun i => (a i / b₂ i) ^ k₀)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (hgood : milneMarkedField (A := A) L (E.project _ R.1) S)
    (expE : (I → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (v : I ⊕ T → ℂ)
    (hu : complexProductExp expE v =
      vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ) (vectorMarked E T R))
    (cd : SchemeRemond E T R c₂ L)
    {d den : ℕ} (index : Fin d ≃ Letter (I ⊕ T))
    {matrix : Matrix (Fin d) (Fin d) (MvPolynomial (I ⊕ T) ℤ)}
    (hclear : ∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (matrix i j) = den • shearFin index i j)
    {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    (σ : K →ₐ[ℚ] Cp) {x₀ : I ⊕ T → Cp} (mem : ∀ i, x₀ i ∈ closure (Set.range σ))
    (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (hw₀ : ∀ a ∈ v₀, ‖σ (a:K)‖ < 1)
    {r u₁ : ℕ} {E₁ : ℝ} {seq : QuantitativeInput r u₁ E₁ x₀}
    (hs : seq.SmallValue) (hr : 0 < r)
    {A₁ C₁ : ℝ} {b₁ : ℕ} (hA : 1 ≤ A₁) (hb₁ : 1 ≤ b₁) (hC : ScaleBound b₁ u₁ C₁)
    (hsize : 4*(u₁:ℝ) ≤ A₁*(Real.log 2/40))
    {stage M q : ℕ → ℕ} {τ : ℂ} {U : Matrix (I ⊕ T) (I ⊕ T) ℂ}
    (hτ : τ ≠ 0) (hU : U.det ≠ 0)
    (stop : Stopped seq A₁ C₁ τ U v p stage q M)
    (imag : K) (himag : imag^2 = -1)
    (hkr : 2 ≤ Fintype.card (I ⊕ T) * r) (hdim : 0 < d)
    (z : ℝ) (hz : 41 ≤ z)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (u T₁ C : ℝ) (hT : 49 ≤ T₁) (hu₀ : 45 ≤ u) (huz : u+3 ≤ z)
    (ball : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F) :
    let n := Fintype.card (I ⊕ T) * r
    let N := fun i => M i ^ n
    let P := fun i => primeWindowSet ⌊seq.powerStage A₁ i (stage i)⌋₊
    let e := Fintype.card I ^ 2 + Fintype.card I + 1 + Fintype.card T
    ∃ W : Finset ℕ, (∀ q ∈ W, Nat.Prime q) ∧ ∃ F : ℕ → IntermediateField K L,
    ∃ _nf : ∀ r, NumberField (F r), ∃ _fin : ∀ r, FiniteDimensional K (F r),
      (∀ r, Normal K (F r)) ∧ ∃ Q : ∀ r, vectorPoints E T (F r),
    ∃ ρ : ∀ r, ∀ ℓ : ↥(P r), (F r ≃ₐ[K] F r) →*
      (((Fin n → Fin d) → ZMod ℓ.val) ≃ₗ[ZMod ℓ.val] ((Fin n → Fin d) → ZMod ℓ.val)),
    (∀ w : I ⊕ T → ℤ, ∀ᶠ r in atTop, ∀ l : ↥(P r),
      ((matrix.map (MvPolynomial.eval w)).det : ZMod l.val) ≠ 0 →
      ∃ (σ₁ : F r ≃ₐ[K] F r) (M : Matrix (Fin d) (Fin d) (ZMod l.val)) (z : ZMod l.val),
        (matrix.map (MvPolynomial.eval w)).map (Int.castRingHom (ZMod l.val)) = z • M ∧
        ∀ v, ρ r l σ₁ v = (Q484.General.tensorMatrix n M).mulVec v) ∧
    ∃ g : ∀ r, (F r ≃ₐ[K] F r) → (Matrix (Fin d) (Fin d) (ZMod (N r)))ˣ,
    (∀ᶠ r in atTop, Module.finrank K (F r) ≤ N r ^ e ∧
    unramifiedOutside K (F r) (W ∪ (N r).primeFactors) ∧
    (Module.finrank ℚ (F r) : ℝ) + Q484.Division.rootDiscr (F r) ≤
      divisionBoundConstant K W * (N r : ℝ) ^ (e + 1) ∧
    N r • Q r = vectorMarked E T R ∧
    vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
      (vectorTower E T (F r) L (Q r)) = complexProductExp expE ((N r : ℂ)⁻¹ • v) ∧
    (∀ t : Lˣ, t ^ N r = 1 → ∃ a₀ : (F r)ˣ,
      Units.map (algebraMap (F r) L).toMonoidHom a₀ = t) ∧
    0 < N r ∧ ∀ [NeZero (N r)],
    (∀ (hdv : ∀ l : ↥(P r), l.val ∣ N r), ∀ σ₁ l v,
      residueMap (Fin n → Fin d) (hdv l) (Q484.Tensor.tensorRelabel n (g r σ₁) v) =
        ρ r l σ₁ (residueMap _ (hdv l) v)) ∧
    letI := vectorAction E T (F r)
    ∃ label : (I ⊕ T → ZMod (N r)) →+ vectorPoints E T (F r),
      (∀ w, vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ) (vectorTower E T (F r) L (label w)) =
        periodValue (complexProductExp expE) (N r) w) ∧
      ∃ (hi : Function.Injective label)
        (ho : ∀ y, N r • y = 0 → ∃ w, label w = y)
        (hf : ∀ g : F r ≃ₐ[K] F r, vectorAct E T g (N r • Q r) = N r • Q r),
      ∀ σ₁, g r σ₁ = reindexUnit index (globalLetter label hi ho (Q r) hf σ₁)) ∧
    ∃ (point : ∀ i w, I ⊕ T → receiveField (F i) p v₀ w)
      (lift : ∀ i w, receiveField (F i) p v₀ w →+* Cp),
    (∀ i w x, ‖lift i w x‖ = ‖x‖) ∧ (∀ i w j, lift i w (point i w j) = x₀ j) ∧
    (∀ i w a, lift i w (algebraMap (F i) (receiveField (F i) p v₀ w) (algebraMap K (F i) a)) = σ a) ∧
    let k := Fintype.card (I ⊕ T) * r
    let rows := fun n => powerForms k τ U v C₁ (seq.powerStage A₁ n (u₁-1)) (seq.powerStage A₁ n) (stage n)
    ∃ j w : ℕ, j < u₁ ∧ w ≤ u₁-j ∧
    (∃ᶠ n in atTop, stage n = j ∧ Module.finrank ℂ (equationSpace ℂ (rows n)) = w) ∧
    ∃ β lam : ℝ, 0 < β ∧ β < 1 ∧ 0 < lam ∧ lam*β < exponent d k ∧
    let D := fun n => ⌈stageD β lam (seq.powerStage A₁ n (stage n))⌉₊
    PaperScale M D ∧
    (∀ b : ℝ, 0 < b → ∀ᶠ n in atTop,
      ‖MvPolynomial.aeval x₀ (MvPolynomial.map (algebraMap ℤ ℚ) (seq.f n))‖ ≤
        (2:ℝ)^(-40*((M n:ℝ)*(D n:ℝ)^b))) ∧
    ∃ accuracy : ℝ, 0 < accuracy ∧
    ∀ (power : ℕ) (E₀ c K₀ C₀ : ℝ),
    2*(2*(z+1)+1) ≤ E₀ → ((2*(k+65):ℕ):ℝ) ≤ c → 10*c ≤ z → 0 ≤ C₀ →
    ∀ (bound : ℕ) (b cGrid : ℝ), 43 ≤ b → b+5 ≤ z → b+2 ≤ cGrid →
    ∀ᶠ n in atTop, stage n = j →
      (∀ w : (I ⊕ T) → ℂ, ∀ l ∈ equationSpace ℂ (rows n), tensorShear k w l ∈ equationSpace ℂ (rows n)) →
      GraphBudget seq τ U v A₁ C₁ j n (M n) index (g n) →
      GraphReceive seq K M D d p power index E₀ z K₀ C₀ accuracy bound b cGrid u T₁ C n
        (F n) v₀ (point n) τ U v (g n) := by
  intro n N P e
  obtain ⟨W,hW,F,nf,hF,hn,Q,ρ,hρ,g,tower⟩ :=
    movingGraphTower E T I milne hc R dense tors powers a b₂ hb hind k₀ hk units S hS hgood
      expE onto ker v hu cd index hclear n N P (stoppedModuli (zero_lt_one.trans_le hA) hc stop)
  letI : ∀ i, NumberField (F i) := nf
  letI : ∀ i, FiniteDimensional K (F i) := hF
  choose point lift isom hp hbase using fun i => movingLifts p σ v₀ hw₀ (F i) x₀ mem
  refine ⟨W,hW,F,nf,hF,hn,Q,ρ,hρ,g,tower,point,lift,isom,hp,hbase,?_⟩
  exact selectedReceiveComparison hs hr hA hb₁ hC hsize hτ hU stop K imag himag hkr hdim e z hz
    flux seed u T₁ C hT hu₀ huz index v₀ W (fun i => ↥(F i)) point lift isom hp g
    (tower.mono fun i h => h.2.2.1) ball

#print axioms selectedTowerComparison
end Q484.QuantTheta

