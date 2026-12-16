import Q484.Mixed.Selected
import Q484.Mixed.DivisionSequence
import Q484.Main.SelectedGrid

namespace Q484.Mixed
open Q484.Main Q484.Geometry Q484.Readout Q484.Scales Q484.Stopping CategoryTheory Filter
open scoped CategoryTheory.MonObj
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} (E : VectorExtension A) (T I : Type)
  [Fintype T] [Fintype I] [Nonempty (I ⊕ T)] [DecidableEq I] [DecidableEq T]
  [CharZero L] [IsAlgClosed L] [AlgebraicGeometry.IsIntegral A.variety.left]
  {C : Type*} [AddCommGroup C]

theorem selected_normal_galois [Algebra.IsAlgebraic K L] (milne : A.MilneFiniteFlat)
    {c : ℕ} (hc : 0 < c) (R : E.points × Additive (T → Kˣ))
    (dense : DenseRange (fun n : ℤ => pointSupport A.variety
      (n • E.project (fieldSource K) R.1).toMul))
    (tors powers : Subgroup Kˣ) (a b : T → Kˣ) (hb : ∀ i, b i ∈ powers)
    (hind : ∀ m : T → ℤ, (∏ i, a i ^ m i) ∈ tors ⊔ powers → m = 0)
    (k : ℕ) (hk : 0 < k) (units : R.2.toMul = fun i => (a i / b i) ^ k)
    (expE : (I → ℂ) →+ C) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (kE : schemePoints E.total (Over.mk (fieldSpecMap K L)) →+ C)
    (kinjE : Function.Injective kE)
    (σ : L →+* ℂ) (cd : SchemeRemond E T R c L)
    {m p B d : ℕ} {τ : ℂ} {U : Matrix (I ⊕ T) (I ⊕ T) ℂ} {v : I ⊕ T → ℂ}
    {j q : ℕ → ℕ} (hB : 0 < B)
    (hs : ∀ᶠ r in atTop, SelectedAt m τ U v p B d r (j r) (q r))
    (alg : ∀ N : ℕ, 0 < N → ∀ z, N • z = 0 → ∃ x, kE x = z) :
    let H := fun r => stageSystem m τ U v d (level B d) (cutoff B) r (j r)
    let P := fun r => primeWindowSet (window B r (j r))
    let N := fun r => (sampledIndex (H r) (P r) (q r)) ^ m
    ∃ F : ℕ → IntermediateField K L, (∀ r, FiniteDimensional K (F r)) ∧
      (∀ r, Normal K (F r)) ∧ ∃ Q : ∀ r, vectorPoints E T (F r),
    ∀ᶠ r in atTop, N r • Q r = vectorMarked E T R ∧
    0 < N r ∧ ∀ [NeZero (N r)],
    letI := vectorAction E T (F r)
    ∃ label : (I ⊕ T → ZMod (N r)) →+ vectorPoints E T (F r),
      (∀ w, vectorEmbedding E T kE σ (vectorTower E T (F r) L (label w)) =
        periodValue (complexProductExp expE) (N r) w) ∧
      ∃ (hi : Function.Injective label)
        (ho : ∀ y, N r • y = 0 → ∃ w, label w = y)
        (hf : ∀ g : F r ≃ₐ[K] F r, vectorAct E T g (N r • Q r) = N r • Q r)
        (hd : ∀ l : ↥(P r), l.val ∣ N r),
      ∀ w : I ⊕ T → ℤ, ∀ l : ↥(P r), ∃ g : F r ≃ₐ[K] F r,
      ∀ z : (Fin m → Letter (I ⊕ T)) → ZMod l.val,
        galOrdered (hd l) label hi ho (Q r) hf m g z =
          ((intTensorShear m w).map (Int.castRingHom (ZMod l.val))).mulVec z := by
  intro H P N
  have hN : ∀ᶠ r in atTop, 0 < N r := (selected_moduli hB hs).2.mono fun _ h => h.1
  obtain ⟨F, hF, hn, Q, hQ⟩ := division_sequence E T milne R expE onto ker kE kinjE N hN
  letI : ∀ r, Normal K (F r) := hn
  have orbit := selected_mixed_galois E T I hc R dense tors powers a b hb hind k hk units
    expE onto ker kE kinjE σ cd hB hs (fun r => ↥(F r)) Q
  refine ⟨F, hF, hn, Q, ?_⟩
  filter_upwards [orbit, hQ] with r ho hq
  refine ⟨hq.1, ho.1, ?_⟩
  intro inst
  exact ho.2 hq.1 (alg _ ho.1) hq.2.1 hq.2.2

end Q484.Mixed

