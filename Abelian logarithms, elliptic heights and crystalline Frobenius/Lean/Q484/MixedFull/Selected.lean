import Q484.MixedFull.Cut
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
def MarkedMixedCut (R : E.points × Additive (T → Kˣ))
    (expE : (I → ℂ) →+ fieldRows E.total ℂ) (u : I ⊕ T → ℂ)
    (m p B d : ℕ) (τ : ℂ) (U : Matrix (I ⊕ T) (I ⊕ T) ℂ) (v : I ⊕ T → ℂ)
    (j q : ℕ → ℕ) (δ : ℝ)
    (f : MvPolynomial (I ⊕ T) ℚ) (a : I ⊕ T → ℤ) {C : Type} [Field C]
    (fp : C) (coeff : TensorWord (I ⊕ T) m → ℚ) : Prop :=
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
          ((2:ℝ)^(M₀^4))⁻¹))

theorem selected_mixed_cut (R : E.points × Additive (T → Kˣ))
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ex : V →+ fieldRows E.total ℂ) (basis : Module.Basis I ℤ ex.ker)
    (t : V ≃ₗ[ℂ] (I → ℂ)) (f : MvPolynomial (I ⊕ T) ℚ) (p : ℕ) {C : Type} [Field C] (fp : C) (hz : fp = 0)
    (h : SelectedComparison (L := L) E T I R ex basis t f p) :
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
    MarkedMixedCut (L := L) E T I R expE u m p B d τ U v j q δ f anchor fp coeff := by
  intro τ power m d B
  unfold SelectedComparison at h
  apply Exists.elim h
  intro frame h
  refine ⟨frame, ?_⟩
  apply Exists.elim h
  intro y h
  refine ⟨y, ?_⟩
  apply Exists.elim h
  intro w h
  refine ⟨w, ?_⟩
  apply Exists.elim h
  intro anchor h
  refine ⟨anchor, ?_⟩
  apply Exists.elim h
  intro coeff h
  refine ⟨coeff, ?_⟩
  apply Exists.elim h
  intro j h
  refine ⟨j, ?_⟩
  apply Exists.elim h
  intro q h
  refine ⟨q, ?_⟩
  intro expE u U v δ
  have hm := h.1
  refine ⟨hm, ?_⟩
  have h := h.2
  have hB := h.1
  refine ⟨hB, ?_⟩
  have h := h.2
  have hτ := h.1
  refine ⟨hτ, ?_⟩
  have h := h.2
  have ker := h.1
  refine ⟨ker, ?_⟩
  have h := h.2
  have hbasis := h.1
  refine ⟨hbasis, ?_⟩
  have h := h.2
  have hu := h.1
  refine ⟨hu, ?_⟩
  have h := h.2
  have hU := h.1
  refine ⟨hU, ?_⟩
  have h := h.2
  have hper := h.1
  refine ⟨hper, ?_⟩
  have h := h.2
  have ha := h.1
  refine ⟨ha, ?_⟩
  have h := h.2
  have hread := h.1
  refine ⟨hread, ?_⟩
  have h := h.2
  have hN := h.1
  refine ⟨hN, ?_⟩
  have h := h.2
  have hD := h.1
  refine ⟨hD, ?_⟩
  have h := h.2
  have hs := h.1
  refine ⟨hs, ?_⟩
  have h := h.2
  exact bounded_mixed_cut (L := L) E T I R expE u m p B d τ U v j q δ h.2 hm hτ hU
    f anchor fp hz coeff hB rfl ha power hread hN hs

end Q484.Mixed


