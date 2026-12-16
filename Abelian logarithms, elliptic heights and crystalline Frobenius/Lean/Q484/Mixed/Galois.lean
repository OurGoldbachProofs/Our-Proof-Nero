import Q484.Mixed.Ordered
namespace Q484.Mixed
open Q484.Main Q484.Geometry Q484.Readout CategoryTheory
open scoped CategoryTheory.MonObj
variable {K L F : Type} [Field F] [Field K] [Field L] [Algebra K L] [Algebra K F] [Algebra F L] [IsScalarTower K F L] [Normal K F]
  {A : AbelianVariety K} (E : VectorExtension A) (T I : Type)
  [Fintype T] [Fintype I] [DecidableEq I] [DecidableEq T] [CharZero L] [IsAlgClosed L] [AlgebraicGeometry.IsIntegral A.variety.left]
  {C : Type*} [AddCommGroup C]

/-- Mixed grid from the lower inclusion in CD Theorem 17. All label maps
are chosen before the prime, residue shift and rows. -/
theorem mixed_galois
    {N c : ℕ} [NeZero N]
    (R : E.points × Additive (T → Kˣ))
    (Q : vectorPoints E T F) (hQ : N • Q = vectorMarked E T R)
    (dense : DenseRange (fun n : ℤ => pointSupport A.variety
      (n • E.project (fieldSource K) R.1).toMul))
    (tors powers : Subgroup Kˣ) (a b : T → Kˣ) (hb : ∀ i, b i ∈ powers)
    (hind : ∀ m : T → ℤ, (∏ i, a i ^ m i) ∈ tors ⊔ powers → m = 0)
    (k : ℕ) (hk : 0 < k) (units : R.2.toMul = fun i => (a i / b i) ^ k)
    (expE : (I → ℂ) →+ C) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (kE : schemePoints E.total (Over.mk (fieldSpecMap K L)) →+ C)
    (kinjE : Function.Injective kE)
    (algebraicE : ∀ z, N • z = 0 → ∃ x, kE x = z)
    (σ : L →+* ℂ)
    (coverE : ∀ y, N • y = 0 → ∃ x, towerPoints K F L E.total x = y)
    (coverμ : ∀ z : Lˣ, z ^ N = 1 → ∃ u : Fˣ,
      Units.map (algebraMap F L).toMonoidHom u = z)
    (cd : SchemeRemond E T R c L) :
    letI := vectorAction E T F
    ∃ label : (I ⊕ T → ZMod N) →+ vectorPoints E T F,
      (∀ v, vectorEmbedding E T kE σ (vectorTower E T F L (label v)) =
        periodValue (complexProductExp expE) N v) ∧
      ∃ (hi : Function.Injective label)
        (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
        (hf : ∀ g : F ≃ₐ[K] F, vectorAct E T g (N • Q) = N • Q),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hd : ℓ ∣ N), c.Coprime ℓ →
      ∀ w : I ⊕ T → ℤ, ∃ g : F ≃ₐ[K] F, ∀ m : ℕ,
      ∀ z : (Fin m → Letter (I ⊕ T)) → ZMod ℓ,
        galOrdered hd label hi ho Q hf m g z =
          ((intTensorShear m w).map (Int.castRingHom (ZMod ℓ))).mulVec z := by
  letI := vectorAction E T F
  obtain ⟨label, hi, hp, ho, orbit⟩ :=
    finite_mixed_grid E T I R Q hQ dense tors powers a b hb hind k hk units
      expE onto ker kE kinjE algebraicE σ coverE coverμ cd
  have hf (g : F ≃ₐ[K] F) : vectorAct E T g (N • Q) = N • Q := by
    rw [hQ, vectorAct_marked]
  refine ⟨label, hp, hi, ho, hf, ?_⟩
  intro ℓ _ hd hc w
  exact ordered_grid E T hd label hi ho Q hf w (orbit ℓ hd hc _)

end Q484.Mixed
