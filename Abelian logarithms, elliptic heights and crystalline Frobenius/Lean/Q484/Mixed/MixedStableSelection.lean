import Q484.Mixed.TraceObstruction
import Q484.Mixed.MixedPeriodSelection
import Q484.Mixed.BoundedStability
import Q484.Mixed.OrientedRoot
import Q484.Mixed.ReduceOrdered
import Q484.Mixed.SelectedAdjusted
import Q484.Mixed.StableWindow
import Q484.Upper.NodeGalois
import Q484.Mixed.Selected
import Q484.Mixed.BoundedSequence
import Q484.Main.SelectedGrid

namespace Q484.Mixed
open Q484.Division NumberField
open Q484.Main Q484.Geometry Q484.Readout Q484.Scales Q484.Stopping CategoryTheory Filter
open scoped CategoryTheory.MonObj
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} (E : VectorExtension A) (T I : Type)
  [Fintype T] [Fintype I] [Nonempty (I ⊕ T)] [DecidableEq I] [DecidableEq T]
  [CharZero L] [IsAlgClosed L] [AlgebraicGeometry.IsIntegral A.variety.left]
  [NumberField K] [IsGalois K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]

open Q484.Upper
open scoped Classical TensorProduct
open MvPolynomial Matrix

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
def BoundedWitness (R : E.points × Additive (T → Kˣ))
    (expE : (I → ℂ) →+ fieldRows E.total ℂ) (u : I ⊕ T → ℂ)
    (m p B d : ℕ) (τ : ℂ) (U : Matrix (I ⊕ T) (I ⊕ T) ℂ) (v : I ⊕ T → ℂ)
    (j q : ℕ → ℕ) (δ : ℝ) : Prop :=
    let H := fun r => stageSystem m τ U v d (level B d) (cutoff B) r (j r)
    let P := fun r => primeWindowSet (window B r (j r))
    let N := fun r => (sampledIndex (H r) (P r) (q r)) ^ m
    let e := Fintype.card I ^ 2 + Fintype.card I + 1 + Fintype.card T
    let M := fun r (l : ↥(P r)) => reducedEquationLattice l.val (H r)
    ∃ W : Finset ℕ, (∀ q ∈ W, Nat.Prime q) ∧ ∃ F : ℕ → IntermediateField K L,
    ∃ (_nf : ∀ r, NumberField (F r)) (_fin : ∀ r, FiniteDimensional K (F r))
      (_norm : ∀ r, Normal K (F r)) (_enum : ∀ r, Fintype (F r ≃ₐ[K] F r)),
    letI : ∀ r, FiniteDimensional K (F r) := _fin
    letI : ∀ r, Normal K (F r) := _norm
    letI : ∀ r, Fintype (F r ≃ₐ[K] F r) := _enum
    (∀ᶠ r in atTop, Module.finrank K (F r) ≤ N r ^ e ∧
      unramifiedOutside K (F r) (W ∪ (N r).primeFactors) ∧
      (Module.finrank ℚ (F r) : ℝ) + Q484.Division.rootDiscr (F r) ≤
        divisionBoundConstant K W * (N r : ℝ) ^ (e + 1)) ∧
    (∃ Q : ∀ r, vectorPoints E T (F r),
    ∀ᶠ r in atTop, Module.finrank K (F r) ≤ N r ^ e ∧
    unramifiedOutside K (F r) (W ∪ (N r).primeFactors) ∧
    (Module.finrank ℚ (F r) : ℝ) + Q484.Division.rootDiscr (F r) ≤
      divisionBoundConstant K W * (N r : ℝ) ^ (e + 1) ∧
    N r • Q r = vectorMarked E T R ∧
    vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
      (vectorTower E T (F r) L (Q r)) = complexProductExp expE ((N r : ℂ)⁻¹ • u) ∧
    0 < N r ∧ ∀ [NeZero (N r)],
    letI := vectorAction E T (F r)
    ∃ label : (I ⊕ T → ZMod (N r)) →+ vectorPoints E T (F r),
      (∀ w, vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ) (vectorTower E T (F r) L (label w)) =
        periodValue (complexProductExp expE) (N r) w) ∧
      ∃ (hi : Function.Injective label)
        (ho : ∀ y, N r • y = 0 → ∃ w, label w = y)
        (hf : ∀ g : F r ≃ₐ[K] F r, vectorAct E T g (N r • Q r) = N r • Q r)
        (hd : ∀ l : ↥(P r), l.val ∣ N r),
      ∀ w : I ⊕ T → ℤ, ∀ l : ↥(P r), ∃ g : F r ≃ₐ[K] F r,
      ∀ z : (Fin m → Letter (I ⊕ T)) → ZMod l.val,
        galOrdered (hd l) label hi ho (Q r) hf m g z =
          ((intTensorShear m w).map (Int.castRingHom (ZMod l.val))).mulVec z) ∧
    ((∀ᶠ r in atTop, SelectedAt m τ U v p B d r (j r) (q r) →
      ∀ [NeZero (N r)] (haux : q r ∣ N r) (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (Q : vectorPoints E T (F r))
        (label : (I ⊕ T → ZMod (N r)) →+ vectorPoints E T (F r)),
      letI := vectorAction E T (F r)
      N r • Q = vectorMarked E T R →
      vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
        (vectorTower E T (F r) L Q) = complexProductExp expE ((N r : ℂ)⁻¹ • u) →
      (∀ w, vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
        (vectorTower E T (F r) L (label w)) = periodValue (complexProductExp expE) (N r) w) →
      ∀ (hi : Function.Injective label)
        (ho : ∀ t, N r • t = 0 → ∃ w, label w = t)
        (hf : ∀ g : F r ≃ₐ[K] F r, vectorAct E T g (N r • Q) = N r • Q)
        (C : ∀ l : ↥(P r), Submodule (ZMod l.val) (TensorWord (I ⊕ T) m → ZMod l.val))
        (hC : ∀ l : ↥(P r), IsCompl (M r l) (C l))
        (z : ∀ l : ↥(P r), C l →ₗ[ZMod l.val] M r l),
        letI : IsGalois K (F r) := towerGalois K (F r)
        ∀ (i : K) (σ : F r →ₐ[ℚ] ℂ), i^2 = -1 →
          (∀ x : F r, σ x = algebraMap L ℂ (x : L)) → σ (algebraMap K (F r) i) = Complex.I →
        Nonempty (NodeOrbitData (fun _ : Fin m => (Sum.inl () : Letter (I ⊕ T))) (P r) haux hdv
          (H r) C hC (globalOrdered label hi ho Q hf m) (Q484.Scales.count B r (j r))
          (window B r (j r)) z ((degree B r (j r) : ℝ)^(-δ)))) →
      ∀ᶠ r in atTop, ∀ z ∈ equationSpace ℂ (H r), ∀ x : I ⊕ T → ℂ,
        tensorShear m x z ∈ equationSpace ℂ (H r))

def SelectedComparison (R : E.points × Additive (T → Kˣ))
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ex : V →+ fieldRows E.total ℂ) (basis : Module.Basis I ℤ ex.ker)
    (t : V ≃ₗ[ℂ] (I → ℂ)) (f : MvPolynomial (I ⊕ T) ℚ) (p : ℕ) : Prop :=
    let τ := (2 : ℂ) * Real.pi * Complex.I
    let power := max 2 f.totalDegree
    let m := Fintype.card (I ⊕ T) * power
    let d := Fintype.card (Fin m → Letter (I ⊕ T))
    let B := 100 * d * m
    ∃ (frame : (I → ℂ) ≃ₗ[ℂ] V) (y : V) (w : T → ℂ)
      (anchor : I ⊕ T → ℤ) (coeff : (Fin m → Letter (I ⊕ T)) → ℚ) (j q : ℕ → ℕ),
    let expE := ex.comp frame.toLinearMap.toAddMonoidHom
    let u := Sum.elim (frame.symm y) (complexTorusFrame.symm w)
    let U := τ • period (T := T) (periodMatrix frame t)⁻¹ τ⁻¹
    let v := Sum.elim (t y) w
    let δ := 1 / (B : ℝ)
    2 ≤ m ∧ 0 < B ∧ τ ≠ 0 ∧
    (∀ z : I → ℂ, expE z = 0 ↔ ∀ i, ∃ n : ℤ, z i = n) ∧
    (∀ i, frame (Pi.single i 1) = (basis i : V)) ∧
    complexProductExp expE u =
      vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ) (vectorMarked E T R) ∧
    IsUnit U.det ∧
    periodComparison (period (periodMatrix frame t) τ) v (τ, -(U *ᵥ v), U) =
      (τ, 0, τ • (1 : Matrix (I ⊕ T) (I ⊕ T) ℂ)) ∧
    aeval (fun i => (anchor i : ℂ)) f ≠ 0 ∧
    (∀ x, continuousRationalFunctional ℂ coeff (sample m τ U x) = U.det ^ power * aeval x f) ∧
    Tendsto (fun r => stageSize d (level B d r) (j r)) atTop atTop ∧
    Tendsto (fun r => degree B r (j r)) atTop atTop ∧
    (∀ᶠ r in atTop, SelectedAt m τ U v p B d r (j r) (q r)) ∧
    let H := fun r => stageSystem m τ U v d (level B d) (cutoff B) r (j r)
    let P := fun r => primeWindowSet (window B r (j r))
    (∀ (F₀ : Type) [Field F₀] (fp : F₀), fp = 0 → ∀ D : ℕ,
      ∀ᶠ r in atTop, (∀ z ∈ equationSpace ℂ (H r), ∀ x : I ⊕ T → ℂ,
        tensorShear m x z ∈ equationSpace ℂ (H r)) →
      2 ≤ Module.finrank ℂ (equationSpace ℂ (H r)) ∧
      let M₀ := sampledIndex (H r) (P r) (q r)
      ∀ (n : ℕ) (nodes : Fin n → I ⊕ T → ℂ) (weight : Option (Fin n) → ℂ),
      (∀ i, ‖nodes i‖ ≤ (M₀:ℝ)^D) → (∀ i, ‖weight i‖ ≤ (M₀:ℝ)^D) →
      ¬ Nonempty (Q484.Criterion.TraceData fp (equationSpace ℂ (H r))
        (continuousRationalFunctional ℂ coeff) weight
        (fun i => aeval (Option.elim i (fun l => (anchor l : ℂ)) nodes) f)
        (fun i => sample m τ U (Option.elim i (fun l => (anchor l : ℂ)) nodes)) none
        ((2:ℝ)^(M₀^4))⁻¹)) ∧
    BoundedWitness (L := L) E T I R expE u m p B d τ U v j q δ

set_option maxRecDepth 4096 in
theorem mixed_stable_selection (milne : A.MilneFiniteFlat) (hI : ∃ i : K, i^2 = -1)
    {c : ℕ} (hc : 0 < c) (R : E.points × Additive (T → Kˣ))
    (dense : DenseRange (fun n : ℤ => pointSupport A.variety
      (n • E.project (fieldSource K) R.1).toMul))
    (tors powers : Subgroup Kˣ) (a b : T → Kˣ) (hb : ∀ i, b i ∈ powers)
    (hind : ∀ m : T → ℤ, (∏ i, a i ^ m i) ∈ tors ⊔ powers → m = 0)
    (k : ℕ) (hk : 0 < k) (units : R.2.toMul = fun i => (a i / b i) ^ k)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (hgood : milneMarkedField (A := A) L (E.project _ R.1) S)
    (hFW : ∀ (M : Type) [Field M] [NumberField M] [Algebra K M] (T : Finset ℕ),
      fwDifferentBound K M T)
    (cd : SchemeRemond E T R c L)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ex : V →+ fieldRows E.total ℂ) (onto : Function.Surjective ex)
    (basis : Module.Basis I ℤ ex.ker)
    (comparison : (ℂ ⊗[ℤ] ex.ker) ≃ₗ[ℂ] V)
    (inclusion : ∀ x : ex.ker, comparison (1 ⊗ₜ[ℤ] x) = (x : V))
    (t : V ≃ₗ[ℂ] (I → ℂ)) (f : MvPolynomial (I ⊕ T) ℚ) (hf : f ≠ 0)
    {p : ℕ} (hp : p.Prime) :
    SelectedComparison (L := L) E T I R ex basis t f p := by
  unfold SelectedComparison
  intro τ power m d B
  obtain ⟨frame,y,w,anchor,coeff,j,q,hm,hB,hτ,ker,hbasis,hu,hU,hper,ha,hread,hN,hD,hs⟩ :=
    mixed_period_selection L E R ex onto basis comparison inclusion t f hf hp
  refine ⟨frame,y,w,anchor,coeff,j,q,?_⟩
  intro expE u U v δ
  refine ⟨hm,hB,hτ,ker,hbasis,hu,hU,hper,ha,hread,hN,hD,hs,?_⟩
  intro H P
  constructor
  · intro F₀ _ fp hz D
    exact trace_obstruction hm hτ hU (Sum.elim (t y) w) f anchor fp hz
      (continuousRationalFunctional ℂ coeff) ha power hread D hN hs
  have he : Function.Surjective (ex.comp frame.toLinearMap.toAddMonoidHom) :=
    onto.comp frame.surjective
  exact bounded_stability E T I milne hI hc R dense tors powers a b hb hind k hk units
    S hS hgood hFW expE he ker u hu cd hB hs rfl (δ := δ) le_rfl

end Q484.Mixed








