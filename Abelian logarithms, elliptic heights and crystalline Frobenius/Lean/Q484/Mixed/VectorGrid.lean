import Q484.Mixed.VectorOrbit
import Q484.Mixed.ComplexTorus
import Q484.Readout.Basis

namespace Q484.Mixed
open Q484.Geometry Q484.Readout
open scoped CategoryTheory.MonObj

variable {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero L]
  {A : AbelianVariety K} (E : VectorExtension A) (T I : Type)

/-- On the marked vector extension and its pure copies, use a single
complex period labelling at all primes of the level. Only the original
semiabelian point enters the Rémond translation hypothesis. -/
theorem vector_grid {C : Type*} [AddCommGroup C]
    {N c : ℕ} [NeZero N]
    (R : E.points × Additive (T → Kˣ))
    (Q : vectorPoints E T L) (hQ : N • Q = vectorMarked E T R)
    (expE : (I → ℂ) →+ C) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (k : vectorPoints E T L →+ C × Additive (T → ℂˣ))
    (kinj : Function.Injective k)
    (algebraic : ∀ z, N • z = 0 → ∃ x, k x = z)
    (remond : ∀ t : productPoints A T L, N • t = 0 → ∃ σ : L ≃ₐ[K] L,
      (∀ y : productPoints A T L, N • y = 0 → act A T σ y = y) ∧
      act A T σ (vectorProject E T Q) = vectorProject E T Q + c • t) :
    ∃ label : (I ⊕ T → ZMod N) →+ vectorPoints E T L,
      Function.Injective label ∧
      (∀ v, k (label v) = periodValue (complexProductExp expE) N v) ∧
      (∀ y, N • y = 0 → ∃ v, label v = y) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hd : ℓ ∣ N), c.Coprime ℓ →
      ∀ u : I ⊕ T → ZMod ℓ, ∃ σ : L ≃ₐ[K] L, ∃ v : I ⊕ T → ZMod N,
      ∀ (x : ℕ) (w : I ⊕ T → ZMod N) (S : I ⊕ T → I ⊕ T → ZMod N),
        vectorAct E T σ (x • Q + label w) = x • Q + label (w + x • v) ∧
        (∀ i, vectorAct E T σ (label (S i)) = label (S i)) ∧
        residueRow hd x (w + x • v) S = coordinateShear u (residueRow hd x w S) := by
  obtain ⟨label, hl, hs, hi, _⟩ := periodLabels_uniform N
    (AddMonoidHom.id (vectorPoints E T L)) (fun _ _ h => h)
    (fun b _ => ⟨b, rfl⟩) k kinj algebraic
    (LinearEquiv.refl ℂ (I ⊕ T → ℂ)) (complexProductExp expE)
    (complexProductExp_onto expE onto) (complexProductExp_ker expE ker)
  refine ⟨label, hi, hl, hs, ?_⟩
  intro ℓ _ hd hc u
  exact vector_orbit E T hd hc R Q hQ label remond u

end Q484.Mixed
