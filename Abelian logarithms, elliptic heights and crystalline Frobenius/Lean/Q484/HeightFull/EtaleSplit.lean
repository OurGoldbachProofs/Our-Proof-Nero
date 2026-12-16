import Q484.HeightFull.EtaleLift

namespace Q484.Height
open IsLocalRing TensorProduct

variable {R S Ω : Type*} [CommRing R] [HenselianLocalRing R]
  [CommRing S] [Algebra R S] [Algebra.Etale R S] [Module.Finite R S]
  [Field Ω] [IsSepClosed Ω] [Algebra R Ω]

theorem etale_point_count (R S Ω : Type*) [CommRing R] [IsLocalRing R]
    [CommRing S] [Algebra R S] [Algebra.Etale R S] [Module.Finite R S]
    [Field Ω] [IsSepClosed Ω] [Algebra R Ω] :
    Nat.card (S →ₐ[R] Ω) = Module.finrank R S := by
  classical
  have : Module.Free R S := Module.free_of_flat_of_isLocalRing
  let e := (Algebra.TensorProduct.liftEquivRight R Ω S Ω).trans
    (Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum Ω (Ω ⊗[R] S))
  let t := Algebra.FormallyEtale.equivPiOfIsSepClosed Ω (Ω ⊗[R] S)
  have : Finite (PrimeSpectrum (Ω ⊗[R] S)) := Finite.of_surjective _ e.surjective
  let _ := Fintype.ofFinite (PrimeSpectrum (Ω ⊗[R] S))
  have h := t.toLinearEquiv.finrank_eq
  rw [Module.finrank_baseChange, Module.finrank_pi_fintype] at h
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, h]
  simp

theorem etale_point_split [IsSepClosed (ResidueField R)] (φ : S →ₐ[R] Ω) :
    ∃ ψ : S →ₐ[R] R, ∀ s, algebraMap R Ω (ψ s) = φ s := by
  classical
  choose lift hl using fun f : S →ₐ[R] ResidueField R => etale_lift f
  let g := fun f => (Algebra.ofId R Ω).comp (lift f)
  have hi : Function.Injective g := by
    intro f f' he
    ext s
    rw [← hl, ← hl f', ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    intro hu
    have hm := hu.map (algebraMap R Ω)
    have hh : algebraMap R Ω (lift f s) = algebraMap R Ω (lift f' s) :=
      DFunLike.congr_fun he s
    rw [map_sub, hh, sub_self] at hm
    exact not_isUnit_zero hm
  have hc : Nat.card (S →ₐ[R] ResidueField R) = Nat.card (S →ₐ[R] Ω) :=
    (etale_point_count R S _).trans (etale_point_count R S Ω).symm
  have hs := (Finite.injective_iff_surjective_of_equiv
    (Finite.card_eq.mp hc).some (f := g)).mp hi
  obtain ⟨f, hf⟩ := hs φ
  exact ⟨lift f, fun s => DFunLike.congr_fun hf s⟩

end Q484.Height


