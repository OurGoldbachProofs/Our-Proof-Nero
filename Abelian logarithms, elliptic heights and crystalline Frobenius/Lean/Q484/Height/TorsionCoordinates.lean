import Q484.Height.MarkedKummer

namespace Q484.Height

variable {I : Type} [LinearOrder I] {N : ℕ} [Fact N.Prime]
  {T : Type} [AddCommGroup T] [Module (ZMod N) T]

/-- A splitting with prescribed toric coordinates and prescribed
elliptic projection. No equivariant section is needed. -/
theorem torsionCoords_of_exact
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

