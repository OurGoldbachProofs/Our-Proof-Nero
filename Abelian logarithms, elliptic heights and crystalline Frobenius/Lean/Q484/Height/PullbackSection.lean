import Q484.Height.VectorTorsion

namespace Q484.Height

variable {A H B K : Type*} [AddCommGroup A] [AddCommGroup H]
  [AddCommGroup B] [AddCommGroup K] (N : ℕ) (p : H →+ A)

def nPullback : AddSubgroup (A × H) where
  carrier := {x | N • x.1 = p x.2}
  zero_mem' := by change N • (0 : A) = p 0; simp
  add_mem' := by
    intro x y hx hy
    change N • x.1 = p x.2 at hx
    change N • y.1 = p y.2 at hy
    change N • (x.1 + y.1) = p (x.2 + y.2)
    rw [smul_add, hx, hy, map_add]
  neg_mem' := by
    intro x hx
    change N • x.1 = p x.2 at hx
    change N • (-x.1) = p (-x.2)
    rw [smul_neg, hx, map_neg]

def nPullbackPr : nPullback N p →+ A where
  toFun x := x.val.1
  map_zero' := rfl
  map_add' _ _ := rfl

theorem nPullbackPr_surjective (hp : Function.Surjective p) :
    Function.Surjective (nPullbackPr N p) := by
  intro a
  obtain ⟨h, hh⟩ := hp (N • a)
  exact ⟨⟨(a, h), hh.symm⟩, rfl⟩

def nPullbackInc : p.ker →+ nPullback N p where
  toFun h := ⟨(0, h.val), by
    change N • (0 : A) = p h.val
    rw [smul_zero]
    exact (show p h.val = 0 from h.property).symm⟩
  map_zero' := rfl
  map_add' x y := Subtype.ext (Prod.ext (zero_add (0 : A)).symm rfl)

theorem nPullbackInc_injective : Function.Injective (nPullbackInc N p) := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : nPullback N p => z.val.2) h)

theorem nPullback_exact (x : nPullback N p) :
    nPullbackPr N p x = 0 ↔ ∃ h, nPullbackInc N p h = x := by
  constructor
  · intro hx
    change x.val.1 = 0 at hx
    have h : N • x.val.1 = p x.val.2 := x.property
    rw [hx, smul_zero] at h
    exact ⟨⟨x.val.2, h.symm⟩, Subtype.ext (Prod.ext hx.symm rfl)⟩
  · rintro ⟨h, rfl⟩
    rfl

theorem pullbackTorsion_injective :
    Function.Injective (torsionProjection N (nPullbackInc N p)) := by
  intro x y h
  exact Subtype.ext (nPullbackInc_injective N p (congrArg Subtype.val h))

theorem pullbackTorsion_exact (x : killedBy N (nPullback N p))
    (hx : torsionProjection N (nPullbackPr N p) x = 0) :
    ∃ h, torsionProjection N (nPullbackInc N p) h = x := by
  obtain ⟨h, hh⟩ := (nPullback_exact N p x.val).mp (congrArg Subtype.val hx)
  refine ⟨⟨h, ?_⟩, Subtype.ext hh⟩
  change N • h = 0
  apply nPullbackInc_injective N p
  rw [map_nsmul, hh, map_zero]
  exact x.property

def pullbackSection : killedBy N A →+ killedBy N (nPullback N p) where
  toFun a := ⟨⟨(a.val, 0), by
    change N • a.val = p 0
    rw [map_zero]
    exact a.property⟩, by
      change N • (⟨(a.val, 0), by
        change N • a.val = p 0
        rw [map_zero]
        exact a.property⟩ : nPullback N p) = 0
      apply Subtype.ext
      apply Prod.ext
      · exact a.property
      · change N • (0 : H) = 0
        exact smul_zero N⟩
  map_zero' := rfl
  map_add' a b := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (zero_add (0 : H)).symm

@[simp] theorem pullbackSection_right (a : killedBy N A) :
    torsionProjection N (nPullbackPr N p) (pullbackSection N p a) = a := rfl

@[simp] theorem pullbackSection_snd (a : killedBy N A) :
    (pullbackSection N p a).val.val.2 = 0 := rfl

variable (p' : K →+ B) (f : A →+ B) (g : H →+ K) (comm : ∀ h, f (p h) = p' (g h))

def nPullbackMap : nPullback N p →+ nPullback N p' where
  toFun x := ⟨(f x.val.1, g x.val.2), by
    change N • f x.val.1 = p' (g x.val.2)
    rw [← map_nsmul, show N • x.val.1 = p x.val.2 from x.property, comm]⟩
  map_zero' := Subtype.ext (Prod.ext (map_zero f) (map_zero g))
  map_add' x y := Subtype.ext (Prod.ext (map_add f x.val.1 y.val.1)
    (map_add g x.val.2 y.val.2))

theorem nPullbackMap_pr (x : nPullback N p) :
    nPullbackPr N p' (nPullbackMap N p p' f g comm x) = f (nPullbackPr N p x) := rfl

/-- In particular this gives equivariance when f and g are the two Galois actions. -/
theorem pullbackSection_natural (a : killedBy N A) :
    torsionProjection N (nPullbackMap N p p' f g comm) (pullbackSection N p a) =
      pullbackSection N p' (torsionProjection N f a) := by
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext rfl (map_zero g)

end Q484.Height
