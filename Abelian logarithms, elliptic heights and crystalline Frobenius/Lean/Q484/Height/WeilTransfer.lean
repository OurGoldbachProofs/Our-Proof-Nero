import Q484.Height.VectorTorsion

namespace Q484.Height

variable {L A : Type} [Field L] [AddCommGroup A] (N : ℕ) [Fact N.Prime]
    (root : killedBy N (Additive Lˣ) ≃+ ZMod N)
    (basis : killedBy N A ≃+ (ZMod N × ZMod N))
    (e : killedBy N A →+ (killedBy N A →+ killedBy N (Additive Lˣ)))

/-- Transport both arguments and the target of the additive Weil pairing. -/
noncomputable def weilTransfer :
    (ZMod N × ZMod N) →ₗ[ZMod N] (ZMod N × ZMod N) →ₗ[ZMod N] ZMod N :=
  let f : (ZMod N × ZMod N) →+ ((ZMod N × ZMod N) →ₗ[ZMod N] ZMod N) :=
    { toFun := fun v =>
        (root.toAddMonoidHom.comp ((e (basis.symm v)).comp
          basis.symm.toAddMonoidHom)).toZModLinearMap N
      map_zero' := by
        apply LinearMap.ext
        intro w
        change root (e (basis.symm 0) (basis.symm w)) = 0
        simp
      map_add' := by
        intro v u
        apply LinearMap.ext
        intro w
        change root (e (basis.symm (v + u)) (basis.symm w)) =
          root (e (basis.symm v) (basis.symm w)) + root (e (basis.symm u) (basis.symm w))
        simp }
  f.toZModLinearMap N

theorem weilTransfer_apply (v w : ZMod N × ZMod N) :
    weilTransfer N root basis e v w = root (e (basis.symm v) (basis.symm w)) := rfl

theorem weilTransfer_alt (alt : ∀ x, e x x = 0) (v : ZMod N × ZMod N) :
    weilTransfer N root basis e v v = 0 := by
  rw [weilTransfer_apply, alt, map_zero]

theorem weilTransfer_perfect (perfect : ∀ x, (∀ y, e x y = 0) → x = 0)
    (v : ZMod N × ZMod N) (hv : ∀ w, weilTransfer N root basis e v w = 0) :
    v = 0 := by
  apply basis.symm.injective
  rw [map_zero]
  apply perfect
  intro y
  apply root.injective
  rw [map_zero]
  have h := hv (basis y)
  rw [weilTransfer_apply, basis.symm_apply_apply] at h
  exact h

end Q484.Height

