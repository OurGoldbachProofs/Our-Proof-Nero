import Mathlib

namespace Q484.Height
open IsLocalRing Polynomial

variable {R S : Type*} [CommRing R] [HenselianLocalRing R]
  [CommRing S] [Algebra R S]

theorem standard_pair_lift (P : StandardEtalePair R)
    (φ : P.Ring →ₐ[R] ResidueField R) :
    ∃ ψ : P.Ring →ₐ[R] R, ∀ s, residue R (ψ s) = φ s := by
  have hx : P.HasMap (φ P.X) := (P.homEquiv φ).property
  have hd := (StandardEtalePair.HasMap.isUnit_derivative_f P hx).ne_zero
  have H := (HenselianLocalRing.TFAE R).out 1 2
  obtain ⟨a,ha,ha₀⟩ := H.mp (inferInstance : HenselianLocalRing R)
    P.f P.monic_f (φ P.X) hx.1 hd
  have hm : P.HasMap a := by
    refine ⟨?_,?_⟩
    · exact ha
    · rw [← residue_ne_zero_iff_isUnit]
      change (Algebra.ofId R (ResidueField R)) (aeval a P.g) ≠ 0
      rw [← aeval_algHom_apply]
      change aeval (residue R a) P.g ≠ 0
      rw [ha₀]
      exact hx.2.ne_zero
  have he : (Algebra.ofId R (ResidueField R)).comp (P.lift a hm) = φ := by
    apply P.hom_ext
    rw [AlgHom.comp_apply,P.lift_X]
    exact ha₀
  exact ⟨P.lift a hm,fun s => DFunLike.congr_fun he s⟩

theorem standard_etale_lift [Algebra.IsStandardEtale R S]
    (φ : S →ₐ[R] ResidueField R) :
    ∃ ψ : S →ₐ[R] R, ∀ s, residue R (ψ s) = φ s := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (StandardEtalePresentation R S))
  obtain ⟨ψ,hψ⟩ := standard_pair_lift P.P (φ.comp P.equivRing.symm.toAlgHom)
  refine ⟨ψ.comp P.equivRing.toAlgHom,?_⟩
  intro s
  simpa using hψ (P.equivRing s)

theorem etale_lift [Algebra.Etale R S] (φ : S →ₐ[R] ResidueField R) :
    ∃ ψ : S →ₐ[R] R, ∀ s, residue R (ψ s) = φ s := by
  haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ.toRingHom
  obtain ⟨f,hf,hs⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) (RingHom.ker φ)
  have hu : IsUnit (φ f) := isUnit_iff_ne_zero.mpr hf
  let χ : Localization.Away f →ₐ[R] ResidueField R :=
    IsLocalization.Away.liftAlgHom f (f := φ) hu
  obtain ⟨ψ,hψ⟩ := standard_etale_lift χ
  refine ⟨ψ.comp (IsScalarTower.toAlgHom R S (Localization.Away f)),?_⟩
  intro s
  have e := hψ (algebraMap S (Localization.Away f) s)
  rw [show χ = IsLocalization.Away.liftAlgHom f (f := φ) hu from rfl,
    IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq] at e
  exact e

end Q484.Height

