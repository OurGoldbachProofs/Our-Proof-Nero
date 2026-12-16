import Q484.Height.Heisenberg

namespace Q484.Height

variable {I A L : Type} [LinearOrder I] [AddCommGroup A] [Field L]
  {H : PairIndex I → Type} [∀ j, AddCommGroup (H j)]
  (p : ∀ j, H j →+ A)

/-- Fibre product of the extensions pulled back to the first coordinate
of each upper triangular pair. -/
def fibreGroup : AddSubgroup ((I → A) × ((j : PairIndex I) → H j)) where
  carrier := {x | ∀ j, p j (x.2 j) = x.1 j.val.1}
  zero_mem' := fun j => map_zero (p j)
  add_mem' := by
    intro x y hx hy j
    change p j (x.2 j + y.2 j) = x.1 j.val.1 + y.1 j.val.1
    rw [map_add, hx j, hy j]
  neg_mem' := by
    intro x hx j
    change p j (-x.2 j) = -x.1 j.val.1
    rw [map_neg, hx j]

def fibreProjection : fibreGroup p →+ (I → A) where
  toFun x := x.val.1
  map_zero' := rfl
  map_add' _ _ := rfl

def fibreComponent (j : PairIndex I) : fibreGroup p →+ H j where
  toFun x := x.val.2 j
  map_zero' := rfl
  map_add' _ _ := rfl

theorem fibreComponent_projection (j : PairIndex I) (x : fibreGroup p) :
    p j (fibreComponent p j x) = fibreProjection p x j.val.1 :=
  x.property j

theorem fibreProjection_surjective (hp : ∀ j, Function.Surjective (p j)) :
    Function.Surjective (fibreProjection p) := by
  intro x
  choose y hy using fun j : PairIndex I => hp j (x j.val.1)
  exact ⟨⟨(x,y),hy⟩,rfl⟩

variable (i : ∀ j, Additive Lˣ →+ H j)
  (hex : ∀ j y, p j y = 0 ↔ ∃ z, i j z = y)

def fibreInjection (exactness : ∀ j y, p j y = 0 ↔ ∃ z, i j z = y) :
    (PairIndex I → Additive Lˣ) →+ fibreGroup p where
  toFun z := ⟨(0, fun j => i j (z j)), fun j => (exactness j _).mpr ⟨z j,rfl⟩⟩
  map_zero' := by
    apply Subtype.ext
    exact Prod.ext rfl (funext fun j => map_zero (i j))
  map_add' x y := by
    apply Subtype.ext
    exact Prod.ext (zero_add (0 : I → A)).symm
      (funext fun j => map_add (i j) (x j) (y j))

theorem fibreInjection_injective (hi : ∀ j, Function.Injective (i j)) :
    Function.Injective (fibreInjection p i hex) := by
  intro x y h
  funext j
  exact hi j (congrArg (fibreComponent p j) h)

theorem fibre_exact (x : fibreGroup p) :
    fibreProjection p x = 0 ↔ ∃ z, fibreInjection p i hex z = x := by
  constructor
  · intro hx
    have h (j : PairIndex I) : ∃ z, i j z = x.val.2 j :=
      (hex j _).mp ((x.property j).trans (congrFun hx j.val.1))
    choose z hz using h
    exact ⟨z, Subtype.ext (Prod.ext hx.symm (funext hz))⟩
  · rintro ⟨z,rfl⟩
    rfl

end Q484.Height
