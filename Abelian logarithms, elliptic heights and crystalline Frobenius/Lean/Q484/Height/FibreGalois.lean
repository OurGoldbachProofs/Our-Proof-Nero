import Q484.Height.FibreCharacter

namespace Q484.Height
variable {I A : Type} [LinearOrder I] [AddCommGroup A]
  {H : PairIndex I → Type} [∀ j, AddCommGroup (H j)]
  {Γ : Type*} [Group Γ] [DistribMulAction Γ A] [∀ j, DistribMulAction Γ (H j)]
  (p : ∀ j, H j →+ A)
  (hp : ∀ (g : Γ) j x, p j (g • x) = g • p j x)

include hp in
private theorem fibreStable (g : Γ) (x : fibreGroup p) :
    (g • x.val.1, g • x.val.2) ∈ fibreGroup p := by
  intro j
  change p j (g • x.val.2 j) = g • x.val.1 j.val.1
  rw [hp g j, x.property j]

abbrev fibreGalois (hp : ∀ (g : Γ) j x, p j (g • x) = g • p j x) :
    DistribMulAction Γ (fibreGroup p) where
  smul g x := ⟨(g • x.val.1, g • x.val.2), fibreStable p hp g x⟩
  one_smul x := Subtype.ext (Prod.ext (one_smul Γ x.val.1) (one_smul Γ x.val.2))
  mul_smul g h x := Subtype.ext (Prod.ext (mul_smul g h x.val.1) (mul_smul g h x.val.2))
  smul_zero g := Subtype.ext (Prod.ext (smul_zero g) (smul_zero g))
  smul_add g x y := Subtype.ext (Prod.ext (smul_add g x.val.1 y.val.1)
    (smul_add g x.val.2 y.val.2))

theorem fibreProjection_smul (g : Γ) (x : fibreGroup p) :
    letI := fibreGalois p hp
    fibreProjection p (g • x) = g • fibreProjection p x := rfl

theorem fibreComponent_smul (g : Γ) (x : fibreGroup p) (j : PairIndex I) :
    letI := fibreGalois p hp
    fibreComponent p j (g • x) = g • fibreComponent p j x := rfl

theorem fibreInjection_smul {L : Type} [Field L] [DistribMulAction Γ (Additive Lˣ)]
    (i : ∀ j, Additive Lˣ →+ H j)
    (hex : ∀ j y, p j y = 0 ↔ ∃ z, i j z = y)
    (hi : ∀ (g : Γ) j z, i j (g • z) = g • i j z)
    (g : Γ) (z : PairIndex I → Additive Lˣ) :
    letI := fibreGalois p hp
    fibreInjection p i hex (g • z) = g • fibreInjection p i hex z := by
  letI := fibreGalois p hp
  apply Subtype.ext
  exact Prod.ext (smul_zero g : g • (0 : I → A) = 0).symm (funext fun j => hi g j (z j))

end Q484.Height

