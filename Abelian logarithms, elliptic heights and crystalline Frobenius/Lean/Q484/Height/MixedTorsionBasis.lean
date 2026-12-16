import Q484.Height.ToricTorsion
import Q484.Height.KilledModule
import Q484.Height.TorsionCoordinates

namespace Q484.Height

variable {I T E A : Type} [LinearOrder I] [AddCommGroup T] [AddCommGroup E]
  [AddCommGroup A] (N : ℕ) [Fact N.Prime]

/-- Construct the mixed torsion basis from bases of the two pure pieces. -/
theorem mixed_torsion_basis_with_module [Module (ZMod N) (killedBy N E)]
    (i : T →+ E) (p : E →+ A)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (exactness : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (divides : Function.Surjective (fun z : T => N • z))
    (torus : killedBy N T ≃+ (PairIndex I → ZMod N))
    (elliptic : killedBy N A ≃+ (I → ZMod N × ZMod N)) :
    ∃ b : killedBy N E ≃+ TorsionCoords I N,
      (∀ y, (b y).1 = elliptic (torsionProjection N p y)) ∧
      ∀ z, b (torsionProjection N i z) = (0,torus z) := by

  obtain ⟨hin,hout,hex⟩ := toric_torsion_exact N i p hi hp exactness divides
  let f := ((torsionProjection N i).comp torus.symm.toAddMonoidHom).toZModLinearMap N
  let q := (elliptic.toAddMonoidHom.comp (torsionProjection N p)).toZModLinearMap N
  have hf : Function.Injective f := hin.comp torus.symm.injective
  have hq : Function.Surjective q := elliptic.surjective.comp hout
  have he (y) : q y = 0 ↔ ∃ z, f z = y := by
    change elliptic (torsionProjection N p y) = 0 ↔
      ∃ z, torsionProjection N i (torus.symm z) = y
    rw [map_eq_zero_iff elliptic elliptic.injective,hex]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨torus z,by rw [torus.symm_apply_apply]⟩
    · rintro ⟨z,rfl⟩
      exact ⟨torus.symm z,rfl⟩
  obtain ⟨b,hb,hc⟩ := torsionCoords_of_exact f q hf hq he
  refine ⟨b,hb,fun z => ?_⟩
  have h := hc (torus z)
  change b (torsionProjection N i (torus.symm (torus z))) = _ at h
  rwa [torus.symm_apply_apply] at h

theorem mixed_torsion_basis
    (i : T →+ E) (p : E →+ A)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (exactness : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (divides : Function.Surjective (fun z : T => N • z))
    (torus : killedBy N T ≃+ (PairIndex I → ZMod N))
    (elliptic : killedBy N A ≃+ (I → ZMod N × ZMod N)) :
    ∃ b : killedBy N E ≃+ TorsionCoords I N,
      (∀ y, (b y).1 = elliptic (torsionProjection N p y)) ∧
      ∀ z, b (torsionProjection N i z) = (0,torus z) := by

  let _ := killedByModule N E
  exact mixed_torsion_basis_with_module N i p hi hp exactness divides torus elliptic

end Q484.Height


