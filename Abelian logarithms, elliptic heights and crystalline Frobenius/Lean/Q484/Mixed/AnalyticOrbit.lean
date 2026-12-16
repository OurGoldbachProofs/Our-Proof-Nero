import Q484.Mixed.Orbit
import Q484.Mixed.Divisible
import Q484.Mixed.ComplexTorus
import Q484.Readout.Basis

namespace Q484.Mixed
open Q484.Geometry Q484.Readout
open scoped CategoryTheory.MonObj

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
  (A : AbelianVariety K) (T I : Type)

/-- Choose the period labels once and realize all admissible residue
translations, fixing all pure columns. The geometric point field L is
algebraically closed. -/
theorem mixed_analytic_orbit {C : Type*} [AddCommGroup C]
    {N c : ℕ} [NeZero N] (milne : A.MilneFiniteFlat)
    (R : A.points × Additive (T → Kˣ))
    (Q : productPoints A T L) (hQ : N • Q = extendMarked A T R)
    (expA : (I → ℂ) →+ C) (onto : Function.Surjective expA)
    (ker : ∀ z, expA z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (k : productPoints A T L →+ C × Additive (T → ℂˣ))
    (kinj : Function.Injective k)
    (algebraic : ∀ z, N • z = 0 → ∃ x, k x = z)
    (remond : ∀ t : productPoints A T L, N • t = 0 → ∃ σ : L ≃ₐ[K] L,
      (∀ y : productPoints A T L, N • y = 0 → act A T σ y = y) ∧
      act A T σ Q = Q + c • t) :
    ∃ label : (I ⊕ T → ZMod N) →+ productPoints A T L,
      Function.Injective label ∧
      (∀ v, k (label v) = periodValue (complexProductExp expA) N v) ∧
      ∀ (ℓ : ℕ) [NeZero ℓ] (hd : ℓ ∣ N), c.Coprime ℓ →
      ∀ u : I ⊕ T → ZMod ℓ, ∃ σ : L ≃ₐ[K] L, ∃ v : I ⊕ T → ZMod N,
      (fun i => ZMod.castHom hd (ZMod ℓ) (v i)) = u ∧
      ∀ (j : ℕ) (w : I ⊕ T → ZMod N) (S : I ⊕ T → I ⊕ T → ZMod N),
        act A T σ (j • Q + label w) = j • Q + label (w + j • v) ∧
        ∀ i, act A T σ (label (S i)) = label (S i) := by
  obtain ⟨label, hl, hs, hi, compat⟩ := periodLabels_uniform N
    (AddMonoidHom.id (productPoints A T L)) (fun _ _ h => h)
    (fun b _ => ⟨b, rfl⟩) k kinj algebraic
    (LinearEquiv.refl ℂ (I ⊕ T → ℂ)) (complexProductExp expA)
    (complexProductExp_onto expA onto) (complexProductExp_ker expA ker)
  refine ⟨label, hi, hl, ?_⟩
  intro ℓ _ hd hc u
  obtain ⟨small, inj, hb⟩ := compat ℓ hd
  exact mixed_row_orbit A T hd hc R Q hQ label small hs inj hb
    (productPoints_divisible A T milne) remond u

end Q484.Mixed
