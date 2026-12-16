import Q484.Main.SectionDimension
import Q484.Mixed.MixedStableSelection
import Q484.Mixed.WholeTrace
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
  [CharZero L] 
  [NumberField K]  [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]

open Q484.Upper Module
open scoped Classical TensorProduct
open MvPolynomial Matrix Q484.Criterion

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
theorem bounded_mixed_cut (R : E.points × Additive (T → Kˣ))
    (expE : (I → ℂ) →+ fieldRows E.total ℂ) (u : I ⊕ T → ℂ)
    (m p B d : ℕ) (τ : ℂ) (U : Matrix (I ⊕ T) (I ⊕ T) ℂ) (v : I ⊕ T → ℂ)
    (j q : ℕ → ℕ) (δ : ℝ)
    (data : BoundedWitness (L := L) E T I R expE u m p B d τ U v j q δ)
    (hm : 2 ≤ m) (hτ : τ ≠ 0) (hU : IsUnit U.det)
    (f : MvPolynomial (I ⊕ T) ℚ) (a : I ⊕ T → ℤ) {C : Type} [Field C]
    (fp : C) (hz : fp = 0) (coeff : TensorWord (I ⊕ T) m → ℚ) (hb : 0 < B)
    (hdim : d = Fintype.card (Fin m → Letter (I ⊕ T)))
    (ha : aeval (fun i => (a i : ℂ)) f ≠ 0)
    (power : ℕ) (read : ∀ z, (continuousRationalFunctional ℂ coeff) (sample m τ U z) = U.det ^ power * aeval z f)
    (hN : Tendsto (fun r => stageSize d (level B d r) (j r)) atTop atTop)
    (sel : ∀ᶠ r in atTop, SelectedAt m τ U v p B d r (j r) (q r)) :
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
      ∀ exponent : ℕ, ∀ᶠ r in atTop,
      2 ≤ Module.finrank ℂ (equationSpace ℂ (H r)) ∧
      let M₀ := sampledIndex (H r) (P r) (q r);
      (let V := equationSpace ℚ (H r) ⊓ LinearMap.ker (rationalFunctional ℚ coeff);
        0 < finrank ℚ V ∧ finrank ℚ V + 1 = finrank ℤ (integralSolutions (H r)) ∧
        (∃ n : ℕ, ∃ base : Module.Basis (Fin n) ℤ (rationalLattice V),
          (∀ i y, |(base i : TensorWord (I ⊕ T) m → ℤ) y| ≤ (2:ℤ)^Scales.count B r (j r)) ∧
          V = Submodule.span ℚ (Set.range fun i => fun y =>
            ((base i : TensorWord (I ⊕ T) m → ℤ) y : ℚ))) ∧
        (∀ L : ℕ, L ≤ M₀^exponent → ∃ y : Option ((I ⊕ T) → Fin L) → PowerSpace (I ⊕ T) m,
          (∀ i, y i ∈ equationSpace ℂ (H r)) ∧ (∀ i, continuousRationalFunctional ℂ coeff (y i) = 0) ∧
          ∀ i, ‖gridJet m τ U f a i - y i‖ ≤ ((2:ℝ)^(M₀^4))⁻¹) ∧
        let N := M₀ ^ m;
        0 < N ∧ ∃ (hqN : q r ∣ N) (hd : ∀ l : ↥(P r), l.val ∣ N),
          ∀ [NeZero N] (G : Type) [Group G]
            (comp : ∀ l : ↥(P r), Submodule (ZMod l.val) (TensorWord (I ⊕ T) m → ZMod l.val))
            (h : ∀ l : ↥(P r), IsCompl (reducedEquationLattice l.val (H r)) (comp l))
            (σ : G →* CoordinateAut (TensorWord (I ⊕ T) m) N) (g : G)
            (z : ∀ l : ↥(P r), comp l →ₗ[ZMod l.val] reducedEquationLattice l.val (H r)),
            FrequencyBudget ((samplingSubgroup (fun _ : Fin m => (Sum.inl () : Letter (I ⊕ T)))
              (P r) hqN hd (fun l => pulledGraph (h l) (z l))).map
                (σ g).toAddEquiv.toAddMonoidHom)
              ((rationalLattice V).toAddSubgroup.map (reduceIntegral N)) (degree B r (j r))) ∧
      (∀ (n : ℕ) (nodes : Fin n → I ⊕ T → ℂ) (weight : Option (Fin n) → ℂ),
      (∀ i, ‖nodes i‖ ≤ (M₀:ℝ)^exponent) → (∀ i, ‖weight i‖ ≤ (M₀:ℝ)^exponent) →
      ¬ Nonempty (TraceData fp (equationSpace ℂ (H r)) (continuousRationalFunctional ℂ coeff) weight
        (fun i => aeval (Option.elim i (fun l => (a l : ℂ)) nodes) f)
        (fun i => sample m τ U (Option.elim i (fun l => (a l : ℂ)) nodes)) none
        ((2:ℝ)^(M₀^4))⁻¹)) ∧
      ¬ ∃ width : ℕ, 0 < width ∧ width ≤ M₀^exponent ∧
        Nonempty (TraceData fp (equationSpace ℂ (H r)) (continuousRationalFunctional ℂ coeff)
          (fun _ : Option (I ⊕ T → Fin width) => 1)
          (fun i => aeval (Q484.Criterion.gridPoint a i) f) (gridJet m τ U f a) none
          ((2:ℝ)^(M₀^4))⁻¹)) := by
  intro H P N e M
  unfold BoundedWitness at data
  obtain ⟨W,hw,F,nf,fin,normal,enum,bounds,labels,stable⟩ := data
  refine ⟨W,hw,F,nf,fin,normal,enum,bounds,labels,?_⟩
  intro models exponent
  have obstruction := trace_obstruction hm hτ hU v f a fp hz (continuousRationalFunctional ℂ coeff) ha power read exponent hN sel
  have near := selected_sections hτ U v f a (continuousRationalFunctional ℂ coeff)
    (U.det ^ power) (pow_ne_zero power hU.ne_zero) ha read exponent hN sel (stable models)
  have basis := selected_section_basis τ U v hb hdim (rationalFunctional ℚ coeff)
  have dim := selected_dimension (by omega : 0 < m) hτ hU.ne_zero hN sel (stable models)
  filter_upwards [stable models,obstruction,near,basis,dim,selected_smaller_budget hb sel]
    with r hs ho hnear hbase hdim' hfreq
  obtain ⟨hdim,hn⟩ := ho hs
  refine ⟨hdim,?_,hn,whole_trace_exclusion (τ := τ) (U := U) (m := sampledIndex (H r) (P r) (q r))
    (D := exponent) ha hn⟩

  obtain ⟨hpos,hqN,hd,hbound⟩ := hfreq
  have hr := rational_section_rank (H r) coeff hnear.1
  have rank := positive_section (H r) (rationalFunctional ℚ coeff) hdim' hr
  refine ⟨rank.1,rank.2,hbase (j r),hnear.2,hpos,hqN,hd,?_⟩
  intro _ G _ C hcompl σ g z
  exact hbound G C hcompl σ g z _ hr

end Q484.Mixed






