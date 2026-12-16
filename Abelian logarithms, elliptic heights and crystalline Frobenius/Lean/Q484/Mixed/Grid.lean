import Q484.Mixed.SchemeRemond
import Q484.Mixed.Support
import Q484.Mixed.NormalizeCharacters

namespace Q484.Mixed
open Q484.Geometry Q484.Readout CategoryTheory
open scoped CategoryTheory.MonObj
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} (E : VectorExtension A) (T I : Type)
  [Fintype T] [CharZero L] [IsAlgClosed L] [AlgebraicGeometry.IsIntegral A.variety.left]
  {C : Type*} [AddCommGroup C]

/-- Mixed grid from the lower inclusion in CD Theorem 17. All label maps
are chosen before the prime, residue shift and rows. -/
theorem mixed_grid
    {N c : ℕ} [NeZero N]
    (R : E.points × Additive (T → Kˣ))
    (Q : vectorPoints E T L) (hQ : N • Q = vectorMarked E T R)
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
    (cd : SchemeRemond E T R c L) :
    ∃ label : (I ⊕ T → ZMod N) →+ vectorPoints E T L,
      Function.Injective label ∧
      (∀ v, vectorEmbedding E T kE σ (label v) = periodValue (complexProductExp expE) N v) ∧
      (∀ y, N • y = 0 → ∃ v, label v = y) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hd : ℓ ∣ N), c.Coprime ℓ →
      ∀ u : I ⊕ T → ZMod ℓ, ∃ σ : L ≃ₐ[K] L, ∃ v : I ⊕ T → ZMod N,
      ∀ (x : ℕ) (w : I ⊕ T → ZMod N) (S : I ⊕ T → I ⊕ T → ZMod N),
        vectorAct E T σ (x • Q + label w) = x • Q + label (w + x • v) ∧
        (∀ i, vectorAct E T σ (label (S i)) = label (S i)) ∧
        residueRow hd x (w + x • v) S = coordinateShear u (residueRow hd x w S) := by
  apply vector_grid_of_embedding E T I R Q hQ expE onto ker kE kinjE algebraicE σ
  refine remond_full E T R (extend_support _ dense) ?_ (remond_of_scheme E T cd) Q hQ
  rw [units]
  exact normalized_characters tors powers a b hb hind k hk

end Q484.Mixed

