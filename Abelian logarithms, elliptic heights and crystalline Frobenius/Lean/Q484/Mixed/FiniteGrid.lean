import Q484.Mixed.Grid
import Q484.Mixed.TowerCover
import Q484.Mixed.LabelDescent
namespace Q484.Mixed
open Q484.Geometry Q484.Readout CategoryTheory
open scoped CategoryTheory.MonObj
variable {K L F : Type} [Field F] [Field K] [Field L] [Algebra K L] [Algebra K F] [Algebra F L] [IsScalarTower K F L] [Normal K F]
  {A : AbelianVariety K} (E : VectorExtension A) (T I : Type)
  [Fintype T] [CharZero L] [IsAlgClosed L] [AlgebraicGeometry.IsIntegral A.variety.left]
  {C : Type*} [AddCommGroup C]

/-- Mixed grid from the lower inclusion in CD Theorem 17. All label maps
are chosen before the prime, residue shift and rows. -/
theorem finite_mixed_grid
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
    ∃ label : (I ⊕ T → ZMod N) →+ vectorPoints E T F,
      Function.Injective label ∧
      (∀ v, vectorEmbedding E T kE σ (vectorTower E T F L (label v)) = periodValue (complexProductExp expE) N v) ∧
      (∀ y, N • y = 0 → ∃ v, label v = y) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hd : ℓ ∣ N), c.Coprime ℓ →
      ∀ u : I ⊕ T → ZMod ℓ, ∃ σ : F ≃ₐ[K] F, ∃ v : I ⊕ T → ZMod N,
      ∀ (x : ℕ) (w : I ⊕ T → ZMod N) (S : I ⊕ T → I ⊕ T → ZMod N),
        vectorAct E T σ (x • Q + label w) = x • Q + label (w + x • v) ∧
        (∀ i, vectorAct E T σ (label (S i)) = label (S i)) ∧
        residueRow hd x (w + x • v) S = coordinateShear u (residueRow hd x w S) := by
  have hQ' : N • vectorTower E T F L Q = vectorMarked E T R := by
    rw [← map_nsmul, hQ, vectorTower_marked]
  obtain ⟨f, hf, hp, hs, orbit⟩ := mixed_grid E T I R _ hQ' dense tors powers a b hb hind
    k hk units expE onto ker kE kinjE algebraicE σ cd
  have inj := vectorTower_injective E T F L
  obtain ⟨label, hl, liftLabel, full⟩ :=
    labelDescent (vectorTower E T F L) inj (vectorTower_cover E T F L coverE coverμ) f hf hs
  refine ⟨label, hl, ?_, full, ?_⟩
  · intro v
    rw [liftLabel, hp]
  intro ℓ _ hd hc u
  obtain ⟨τ, v, action⟩ := orbit ℓ hd hc u
  refine ⟨τ.restrictNormal F, v, ?_⟩
  intro x w S
  obtain ⟨row, columns, shear⟩ := action x w S
  refine ⟨inj ?_, ?_, shear⟩
  · rw [vectorTower_act]
    simp only [map_add (vectorTower E T F L), map_nsmul (vectorTower E T F L), liftLabel]
    exact row
  · intro i
    apply inj
    rw [vectorTower_act, liftLabel]
    exact columns i

end Q484.Mixed

