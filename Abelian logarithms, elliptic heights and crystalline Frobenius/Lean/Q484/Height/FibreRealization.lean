import Q484.Height.FibreGalois

namespace Q484.Height

variable {I A L X : Type} [LinearOrder I] [AddCommGroup A] [Field L] [AddCommGroup X]
  {H : PairIndex I → Type} [∀ j, AddCommGroup (H j)]
  (π : ∀ j, H j →+ A) (ι : ∀ j, Additive Lˣ →+ H j)
  (hex : ∀ j y, π j y = 0 ↔ ∃ z, ι j z = y)
  (φ : X ≃+ fibreGroup π)

def realizedInjection : (PairIndex I → Additive Lˣ) →+ X :=
  φ.symm.toAddMonoidHom.comp (fibreInjection π ι hex)

def realizedProjection : X →+ (I → A) :=
  (fibreProjection π).comp φ.toAddMonoidHom

def realizedComponent (j : PairIndex I) : X →+ H j :=
  (fibreComponent π j).comp φ.toAddMonoidHom

variable {Γ : Type*} [Group Γ] [DistribMulAction Γ A] [DistribMulAction Γ X]
  [∀ j, DistribMulAction Γ (H j)]

theorem fibre_realization (inj : ∀ j, Function.Injective (ι j))
    (surj : ∀ j, Function.Surjective (π j))
    (pr : ∀ (g : Γ) j y, π j (g • y) = g • π j y)
    (equiv : letI := fibreGalois π pr
             ∀ (g : Γ) y, φ (g • y) = g • φ y) :
    let i := realizedInjection π ι hex φ
    let p := realizedProjection π φ
    let f := realizedComponent π φ
    Function.Injective i ∧ Function.Surjective p ∧
    (∀ y, p y = 0 ↔ ∃ z, i z = y) ∧
    (∀ (g : Γ) y, p (g • y) = g • p y) ∧
    (∀ j y, π j (f j y) = p y j.val.1) ∧
    (∀ j z, f j (i z) = ι j (z j)) ∧
    (∀ (g : Γ) j y, f j (g • y) = g • f j y) := by
  letI := fibreGalois π pr
  intro i p f
  refine ⟨φ.symm.injective.comp (fibreInjection_injective π ι hex inj),
    (fibreProjection_surjective π surj).comp φ.surjective, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    change fibreProjection π (φ y) = 0 ↔ ∃ z, φ.symm (fibreInjection π ι hex z) = y
    rw [fibre_exact π ι hex]
    apply exists_congr
    intro z
    constructor
    · intro h
      rw [h, φ.symm_apply_apply]
    · intro h
      exact (φ.apply_symm_apply _).symm.trans (congrArg φ h)
  · intro g y
    change fibreProjection π (φ (g • y)) = g • fibreProjection π (φ y)
    rw [equiv g y]
    exact fibreProjection_smul π pr g (φ y)
  · intro j y
    exact fibreComponent_projection π j (φ y)
  · intro j z
    change fibreComponent π j (φ (φ.symm (fibreInjection π ι hex z))) = _
    rw [φ.apply_symm_apply]
    rfl
  · intro g j y
    change fibreComponent π j (φ (g • y)) = g • fibreComponent π j (φ y)
    rw [equiv g y]
    exact fibreComponent_smul π pr g (φ y) j

end Q484.Height

