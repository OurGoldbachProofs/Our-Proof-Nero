import Q484.SignedFull.CharacterTransport
import Q484.Signed.RationalVeloImage
import Q484.Signed.CMPhysicalIndependent

namespace Q484.Signed
open Q484.Height Q484.Rank
open scoped TensorProduct

local instance characterPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

set_option maxHeartbeats 2400000 in
theorem cm_character_physical {I : Type} {ι : I → Type}
    [∀ i, Fintype (ι i)]
    (W : I → WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p.val] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]
    (F : Subfield K) (E' : WeierstrassCurve K)
    [∀ i q, TopologicalSpace (bernardiFibre (W i) q)]
    (D : ∀ i, SigmaBernardiData (W i) p K F E')
    (v : ∀ i, ι i → ((W i).map (Int.castRingHom ℚ)).Point)
    (hv : ∀ i, LinearIndependent ℚ (fun j => rationalTensor _ (v i j)))
    {L G : Type} [Field L] [Algebra ℚ L] [Group G]
    [Module L (ℚ ⊗[ℤ] E'.toAffine.Point)] [IsScalarTower ℚ L (ℚ ⊗[ℤ] E'.toAffine.Point)]
    (σ : L ≃ₐ[ℚ] L) (hinv : Function.Involutive σ)
    (hfix : ∀ a : L, σ a = a → ∃ b : ℚ, algebraMap ℚ L b = a) :
    let V := ℚ ⊗[ℤ] E'.toAffine.Point
    let P := fun i j => rationalTensor E'.toAffine.Point
      ((D i).isog.φ (bernardiShortPoint (W i) (D i).hW K (v i j)))
    ∀ τ : I → V →+ V, (∀ i (a : L) (x : V), τ i (a • x) = σ a • τ i x) →
      (∀ i j, τ i (P i j) = P i j) →
      ∀ χ : I → G →* L, Function.Injective χ → ∀ ρ : G → Module.End L V,
      (∀ g i j, ρ g (P i j) = χ i g • P i j) →
      LinearIndependent L (fun a : Σ i, ι i => P a.1 a.2) ∧
      LinearIndependent ℚ (fun a : Σ i, ι i => P a.1 a.2) := by
  intro V P τ hτ hP χ hd ρ he
  refine character_transport_union P ?_ σ hinv hfix τ hτ hP χ hd ρ he
  intro i
  let j : ((W i).map (Int.castRingHom ℚ)).Point →+
      ((bernardiCurve (W i)).map (algebraMap ℚ K)).toAffine.Point :=
    { toFun := bernardiShortPoint (W i) (D i).hW K
      map_zero' := rfl
      map_add' := bernardi_short_add (W i) (D i).hW K }
  letI := (D i).isog.kernel
  have hi := character_transport_injective j (bernardi_short_injective (W i) (D i).hW K)
    (D i).isog.φ
  exact (hv i).map' _ (LinearMap.ker_eq_bot.mpr hi)

end Q484.Signed
