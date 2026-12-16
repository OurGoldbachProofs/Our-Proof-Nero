import Q484.Height.ToricTorsion
import Q484.Height.KilledModule
import Q484.Height.MarkedKummer

namespace Q484.Height

variable {I : Type} [LinearOrder I] [Fintype I] {N : ℕ} [NeZero N]
  {T : Type} [AddCommGroup T] [Module (ZMod N) T]

/-- The finite product of free modules admits a lift for composite N, with prescribed
elliptic projection. No equivariant section is needed. -/
theorem torsionCoords_composite
    (i : (PairIndex I → ZMod N) →ₗ[ZMod N] T)
    (p : T →ₗ[ZMod N] (I → ZMod N × ZMod N))
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (exactness : ∀ y, p y = 0 ↔ ∃ z, i z = y) :
    ∃ b : T ≃+ TorsionCoords I N, (∀ y, (b y).1 = p y) ∧
      ∀ z, b (i z) = (0,z) := by
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hs' (x) : p (s x) = x := DFunLike.congr_fun hs x
  have hz (z) : p (i z) = 0 := (exactness _).mpr ⟨z,rfl⟩
  let f : TorsionCoords I N →+ T := {
    toFun := fun x => s x.1 + i x.2
    map_zero' := by simp
    map_add' := by
      intro x y
      simp only [Prod.fst_add,Prod.snd_add,map_add]
      abel }
  have hf (x) : p (f x) = x.1 := by
    change p (s x.1 + i x.2) = x.1
    rw [map_add,hs',hz,add_zero]
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨x,z⟩ ⟨y,w⟩ h
      have hxy : x = y := (hf _).symm.trans ((congrArg p h).trans (hf _))
      subst y
      change s x + i z = s x + i w at h
      rw [hi (add_left_cancel h)]
    · intro y
      obtain ⟨z,hz'⟩ := (exactness (y - s (p y))).mp (by rw [map_sub,hs',sub_self])
      refine ⟨(p y,z),?_⟩
      change s (p y) + i z = y
      rw [hz']
      abel
  let a := AddEquiv.ofBijective f bij
  refine ⟨a.symm,?_,?_⟩
  · intro y
    have h : p (a (a.symm y)) = (a.symm y).1 := hf _
    rw [a.apply_symm_apply] at h
    exact h.symm
  · intro z
    apply a.injective
    rw [a.apply_symm_apply]
    change i z = s 0 + i z
    rw [map_zero,zero_add]

end Q484.Height


namespace Q484.Height

variable {I T E A : Type} [LinearOrder I] [Fintype I] [AddCommGroup T] [AddCommGroup E]
  [AddCommGroup A] (N : ℕ) [NeZero N]

/-- Construct the mixed torsion basis from bases of the two pure pieces. -/
theorem composite_mixed_torsion_basis_with_module [Module (ZMod N) (killedBy N E)]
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
  obtain ⟨b,hb,hc⟩ := torsionCoords_composite f q hf hq he
  refine ⟨b,hb,fun z => ?_⟩
  have h := hc (torus z)
  change b (torsionProjection N i (torus.symm (torus z))) = _ at h
  rwa [torus.symm_apply_apply] at h

theorem composite_mixed_torsion_basis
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
  exact composite_mixed_torsion_basis_with_module N i p hi hp exactness divides torus elliptic

end Q484.Height



