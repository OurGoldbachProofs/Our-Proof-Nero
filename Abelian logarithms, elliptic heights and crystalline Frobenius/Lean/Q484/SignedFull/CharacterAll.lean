import Q484.SignedFull.CharacterBasis
import Q484.SignedFull.CharacterDistinct
import Q484.SignedFull.CharacterPhysical

namespace Q484.Signed
open Q484.Height Q484.Rank
open scoped TensorProduct

local instance characterAllPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

set_option maxHeartbeats 2400000 in
theorem cm_character_all {I : Type} {ι : I → Type}
    [∀ i, Fintype (ι i)]
    (W : I → WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p.val] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]
    (F : Subfield K) (E' : WeierstrassCurve K)
    [∀ i q, TopologicalSpace (bernardiFibre (W i) q)]
    (D : ∀ i, SigmaBernardiData (W i) p K F E')
    (v : ∀ i, ι i → ((W i).map (Int.castRingHom ℚ)).Point)
    (b : ∀ i, Module.Basis (ι i) ℤ (((W i).map (Int.castRingHom ℚ)).Point ⧸
      Submodule.torsion ℤ ((W i).map (Int.castRingHom ℚ)).Point))
    (hv : ∀ i j, (Submodule.torsion ℤ _).mkQ (v i j) = b i j)
    {L G : Type} [Field L] [Algebra ℚ L] [Group G]
    [Module L (ℚ ⊗[ℤ] E'.toAffine.Point)] [IsScalarTower ℚ L (ℚ ⊗[ℤ] E'.toAffine.Point)]
    (σ : L ≃ₐ[ℚ] L) (hinv : Function.Involutive σ)
    (hfix : ∀ a : L, σ a = a → ∃ b : ℚ, algebraMap ℚ L b = a)
    (hσ : ∃ x : L, σ x ≠ x) :
    let V := ℚ ⊗[ℤ] E'.toAffine.Point
    let P := fun i j => rationalTensor E'.toAffine.Point
      ((D i).isog.φ (bernardiShortPoint (W i) (D i).hW K (v i j)))
    ∀ τ : I → V →+ V, (∀ i (a : L) (x : V), τ i (a • x) = σ a • τ i x) →
      (∀ i j, τ i (P i j) = P i j) →
      ∀ χ : I → G →* L, ∀ ρ : G → Module.End L V,
      (∀ g i j, ρ g (P i j) = χ i g • P i j) →
      ∀ (H : I → I → Type*) [∀ i j, AddCommGroup (H i j)] [∀ i j, Module L (H i j)]
        (action : ∀ i j, G → Module.End L (H i j)) (conj : ∀ i j, H i j →+ H i j),
        (∀ i j, Function.Involutive (conj i j)) →
        (∀ i j (c : L) (w : H i j), conj i j (c • w) = σ c • conj i j w) →
        (∀ i j (w : H i j), (∀ g, action i j g w = w) →
          ∀ g, action i j g (conj i j w) = conj i j w) →
        ∀ comp : ∀ i j, H i j, (∀ i j, i ≠ j → comp i j ≠ 0) →
        (∀ i j g, χ j g • action i j g (comp i j) = χ i g • comp i j) →
        (∀ i j, i ≠ j → ∀ w : H i j, (∀ g, action i j g w = w) → conj i j w = w → w = 0) →
      LinearIndependent L (fun a : Σ i, ι i => P a.1 a.2) ∧
      LinearIndependent ℚ (fun a : Σ i, ι i => P a.1 a.2) := by

  intro V P τ hτ hP χ ρ he H _ _ action conj hconj semi stable comp hne law separate
  have hd := character_distinct χ σ hinv hσ H action conj hconj semi stable comp hne law separate
  exact cm_character_physical W p K F E' D v (fun i => character_basis (b i) (v i) (hv i))
    σ hinv hfix τ hτ hP χ hd ρ he

end Q484.Signed
