import Q484.Mixed.VectorGrid
import Q484.Mixed.RootDescent

namespace Q484.Mixed
open Q484.Geometry Q484.Readout CategoryTheory
open scoped CategoryTheory.MonObj
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} (E : VectorExtension A) (T I : Type)
  {C : Type*} [AddCommGroup C]
  (kE : schemePoints E.total (Over.mk (fieldSpecMap K L)) →+ C)
  (σ : L →+* ℂ)

def vectorEmbedding : vectorPoints E T L →+ C × Additive (T → ℂˣ) where
  toFun x := (kE x.1, Additive.ofMul (fun i => Units.map σ.toMonoidHom (x.2.toMul i)))
  map_zero' := by
    apply Prod.ext
    · exact map_zero kE
    · apply Additive.toMul.injective
      funext i
      exact map_one (Units.map σ.toMonoidHom)
  map_add' x y := by
    apply Prod.ext
    · exact map_add kE _ _
    · apply Additive.toMul.injective
      funext i
      exact map_mul (Units.map σ.toMonoidHom) _ _

theorem vectorEmbedding_injective (kinjE : Function.Injective kE) :
    Function.Injective (vectorEmbedding E T kE σ) := by
  intro x y h
  apply Prod.ext
  · exact kinjE (congrArg Prod.fst h)
  · apply Additive.toMul.injective
    funext i
    apply Units.ext
    apply σ.injective
    exact congrArg (fun z : C × Additive (T → ℂˣ) => ((z.2.toMul i : ℂˣ) : ℂ)) h

theorem vectorEmbedding_algebraic [IsAlgClosed L] {N : ℕ} [NeZero N]
    (algebraicE : ∀ z, N • z = 0 → ∃ x, kE x = z) :
    ∀ z, N • z = 0 → ∃ x, vectorEmbedding E T kE σ x = z := by
  intro z hz
  obtain ⟨y, hy⟩ := algebraicE z.1 (congrArg Prod.fst hz)
  have ht : z.2.toMul ^ N = 1 := by
    have h : N • z.2 = 0 := congrArg Prod.snd hz
    simpa using congrArg Additive.toMul h
  choose u hu using fun i => root_descent σ N (NeZero.ne N) (z.2.toMul i)
    (by simpa using congrFun ht i)
  refine ⟨(y, Additive.ofMul u), Prod.ext hy ?_⟩
  apply Additive.toMul.injective
  exact funext hu

variable [CharZero L] [IsAlgClosed L]

/-- Apply the grid construction using only the vector-extension torsion descent. -/
theorem vector_grid_of_embedding
    {N c : ℕ} [NeZero N]
    (R : E.points × Additive (T → Kˣ))
    (Q : vectorPoints E T L) (hQ : N • Q = vectorMarked E T R)
    (expE : (I → ℂ) →+ C) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (kE : schemePoints E.total (Over.mk (fieldSpecMap K L)) →+ C)
    (kinjE : Function.Injective kE)
    (algebraicE : ∀ z, N • z = 0 → ∃ x, kE x = z)
    (σ : L →+* ℂ)
    (remond : ∀ t : productPoints A T L, N • t = 0 → ∃ σ : L ≃ₐ[K] L,
      (∀ y : productPoints A T L, N • y = 0 → act A T σ y = y) ∧
      act A T σ (vectorProject E T Q) = vectorProject E T Q + c • t) :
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
  exact vector_grid E T I R Q hQ expE onto ker (vectorEmbedding E T kE σ)
    (vectorEmbedding_injective E T kE σ kinjE)
    (vectorEmbedding_algebraic E T kE σ algebraicE) remond

end
end Q484.Mixed
