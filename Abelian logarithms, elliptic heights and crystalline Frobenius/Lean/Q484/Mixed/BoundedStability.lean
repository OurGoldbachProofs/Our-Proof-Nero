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
open scoped Classical

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem bounded_stability (milne : A.MilneFiniteFlat) (hI : ∃ i : K, i^2 = -1)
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
    (expE : (I → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (u : I ⊕ T → ℂ)
    (hu : complexProductExp expE u =
      vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ) (vectorMarked E T R))
    (cd : SchemeRemond E T R c L)
    {m p B d : ℕ} {τ : ℂ} {U : Matrix (I ⊕ T) (I ⊕ T) ℂ} {v : I ⊕ T → ℂ}
    {j q : ℕ → ℕ} (hB : 0 < B)
    (hs : ∀ᶠ r in atTop, SelectedAt m τ U v p B d r (j r) (q r))
    (hdim : d = Fintype.card (Fin m → Letter (I ⊕ T)))
    {δ : ℝ} (hδ : 1 / (B : ℝ) ≤ δ) :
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
        tensorShear m x z ∈ equationSpace ℂ (H r)) := by
  intro H P N e M
  obtain ⟨W, hw, F, nf, hF, hn, Q, data⟩ :=
    selected_adjusted_galois E T I milne hc R dense tors powers a b hb hind k hk units
      S hS hgood hFW expE onto ker u hu cd hB hs
  letI : ∀ r, FiniteDimensional K (F r) := hF
  letI : ∀ r, Normal K (F r) := hn
  letI enum : ∀ r, Fintype (F r ≃ₐ[K] F r) := fun r => Fintype.ofFinite _
  refine ⟨W, hw, F, nf, hF, hn, enum, data.mono (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩), ⟨Q,data⟩, ?_⟩
  intro models
  choose C hC using fun r (l : ↥(P r)) => Submodule.exists_isCompl (M r l)
  letI : ∀ r, ∀ l : ↥(P r), Fintype (C r l →ₗ[ZMod l.val] M r l) :=
    fun r l => by
      letI : NeZero l.val := ⟨(primeWindow_mem l.property).2.2.ne_zero⟩
      letI : Finite (C r l) := Finite.of_injective
        (fun v : C r l => (v : TensorWord (I ⊕ T) m → ZMod l.val)) Subtype.val_injective
      letI : Finite (M r l) := Finite.of_injective
        (fun v : M r l => (v : TensorWord (I ⊕ T) m → ZMod l.val)) Subtype.val_injective
      letI : Finite (C r l →ₗ[ZMod l.val] M r l) :=
        Finite.of_injective (fun f : C r l →ₗ[ZMod l.val] M r l => ⇑f)
          (fun _ _ he => LinearMap.ext (congrFun he))
      exact Fintype.ofFinite _
  apply stable_window m τ U v hdim (hs.mono fun _ h => h.stage) hB hδ
    (Module.finrank ℚ K : ℝ) (G := fun r => F r ≃ₐ[K] F r) C hC
  obtain ⟨hy, _⟩ := selected_moduli hB hs
  filter_upwards [hs, data, models, hy.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0]
    with r hr hdata hm hy' hpos
  obtain ⟨_, _, _, eq, val, hp, lab⟩ := hdata
  letI : NeZero (N r) := ⟨hp.ne'⟩
  letI := vectorAction E T (F r)
  letI : IsGalois K (F r) := towerGalois K (F r)
  obtain ⟨label, hl, hi, ho, hf, hdv, orbit⟩ := lab
  refine ⟨fun l => galOrdered (hdv l) label hi ho (Q r) hf m, orbit, ?_⟩
  intro z
  obtain ⟨_,_,_,_,_,_,haux,_,_⟩ := hr.sampling
  obtain ⟨i,hii,hσ⟩ := node_embedding_tower (L := L) hI
  obtain ⟨σ,hσ',hiσ⟩ := hσ (F r)
  obtain ⟨cert⟩ := hm hr haux hdv (Q r) label eq val hl hi ho hf (C r) (hC r) z i σ hii hσ' hiσ
  have hc' : 0 < Q484.Scales.count B r (j r) := pow_pos hpos _
  have ht := NodeOrbitData.upper (fun _ : Fin m => (Sum.inl () : Letter (I ⊕ T)))
    (P r) haux hdv (H r) (C r) (hC r) (globalOrdered label hi ho (Q r) hf m)
    _ _ z _ hc' hy' (fun _ hl => (primeWindow_mem hl).1.le) cert
  have eqρ : (fun l : ↥(P r) => reduceRepresentation (hdv l)
      (globalOrdered label hi ho (Q r) hf m)) =
      (fun l => galOrdered (hdv l) label hi ho (Q r) hf m) :=
    funext fun l => reduce_ordered_any (hdv l) label hi ho (Q r) hf m _
  rw [eqρ] at ht
  exact ht

end Q484.Mixed






