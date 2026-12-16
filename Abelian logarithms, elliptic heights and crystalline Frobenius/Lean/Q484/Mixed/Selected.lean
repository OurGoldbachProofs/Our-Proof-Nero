import Q484.Mixed.Galois
import Q484.Main.SelectedGrid

namespace Q484.Mixed
open Q484.Main Q484.Geometry Q484.Readout Q484.Scales Q484.Stopping CategoryTheory Filter
open scoped CategoryTheory.MonObj
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} (E : VectorExtension A) (T I : Type)
  [Fintype T] [Fintype I] [Nonempty (I ⊕ T)] [DecidableEq I] [DecidableEq T]
  [CharZero L] [IsAlgClosed L] [AlgebraicGeometry.IsIntegral A.variety.left]
  {C : Type*} [AddCommGroup C]

theorem selected_mixed_galois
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
    (F : ℕ → Type) [∀ r, Field (F r)] [∀ r, Algebra K (F r)]
    [∀ r, Algebra (F r) L] [∀ r, IsScalarTower K (F r) L]
    [∀ r, Normal K (F r)] (Q : ∀ r, vectorPoints E T (F r)) :
    let H := fun r => stageSystem m τ U v d (level B d) (cutoff B) r (j r)
    let P := fun r => primeWindowSet (window B r (j r))
    let N := fun r => (sampledIndex (H r) (P r) (q r)) ^ m
    ∀ᶠ r in atTop, 0 < N r ∧ ∀ [NeZero (N r)],
    N r • Q r = vectorMarked E T R →
    (∀ z, N r • z = 0 → ∃ x, kE x = z) →
    (∀ y, N r • y = 0 → ∃ x, towerPoints K (F r) L E.total x = y) →
    (∀ z : Lˣ, z ^ N r = 1 → ∃ u : (F r)ˣ,
      Units.map (algebraMap (F r) L).toMonoidHom u = z) →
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
  obtain ⟨hy, hd⟩ := selected_moduli hB hs
  filter_upwards [hd, hy.eventually (eventually_ge_atTop c)] with r hr hlarge
  refine ⟨hr.1, ?_⟩
  intro _ hQ algebraicE coverE coverμ
  letI := vectorAction E T (F r)
  obtain ⟨label, hp, hi, ho, hf, orbit⟩ :=
    mixed_galois E T I R _ hQ dense tors powers a b hb hind k hk units
      expE onto ker kE kinjE algebraicE σ coverE coverμ cd
  refine ⟨label, hp, hi, ho, hf, hr.2, ?_⟩
  intro w l
  have hlt : c < l.val := hlarge.trans_lt (primeWindow_mem l.property).1
  have cop : c.Coprime l.val := ((primeWindow_mem l.property).2.2.coprime_iff_not_dvd.mpr
    (fun h => hlt.not_ge (Nat.le_of_dvd hc h))).symm
  obtain ⟨g, hg⟩ := orbit l.val (hr.2 l) cop w
  exact ⟨g, hg m⟩

end Q484.Mixed

