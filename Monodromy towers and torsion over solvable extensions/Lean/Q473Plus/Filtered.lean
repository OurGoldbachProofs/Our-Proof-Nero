import Mathlib

namespace Q473Plus

/-- A single additive equivalence carries all layers at once. -/
structure FilteredEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (F : ℕ → AddSubgroup A) (G : ℕ → AddSubgroup B) where
  equiv : A ≃+ B
  layer : ∀ h x, equiv x ∈ G h ↔ x ∈ F h

namespace FilteredEquiv

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {F : ℕ → AddSubgroup A} {G : ℕ → AddSubgroup B} {H : ℕ → AddSubgroup C}

def symm (e : FilteredEquiv F G) : FilteredEquiv G F where
  equiv := e.equiv.symm
  layer h x := by simpa using (e.layer h (e.equiv.symm x)).symm

def trans (e : FilteredEquiv F G) (f : FilteredEquiv G H) : FilteredEquiv F H where
  equiv := e.equiv.trans f.equiv
  layer h x := (f.layer h (e.equiv x)).trans (e.layer h x)

def restrict (e : FilteredEquiv F G) (h : ℕ) : F h ≃+ G h where
  toFun x := ⟨e.equiv x, (e.layer h x).mpr x.property⟩
  invFun y := ⟨e.equiv.symm y, (e.symm.layer h y).mpr y.property⟩
  left_inv x := Subtype.ext (e.equiv.symm_apply_apply x)
  right_inv y := Subtype.ext (e.equiv.apply_symm_apply y)
  map_add' x y := Subtype.ext (map_add e.equiv x.val y.val)

theorem inclusion (e : FilteredEquiv F G) {i j : ℕ}
    (a : F i ≤ F j) (b : G i ≤ G j) (x : F i) :
    e.restrict j (AddSubgroup.inclusion a x) =
      AddSubgroup.inclusion b (e.restrict i x) := rfl

end FilteredEquiv

variable {P : Type*} {M : P → Type*} [∀ p, AddCommGroup (M p)]

def productLayers (F : ∀ p, ℕ → AddSubgroup (M p)) (h : ℕ) :
    AddSubgroup (∀ p, M p) where
  carrier := {x | ∀ p, x p ∈ F p h}
  zero_mem' p := (F p h).zero_mem
  add_mem' hx hy p := (F p h).add_mem (hx p) (hy p)
  neg_mem' hx p := (F p h).neg_mem (hx p)

def productEquiv {N : P → Type*} [∀ p, AddCommGroup (N p)]
    {F : ∀ p, ℕ → AddSubgroup (M p)} {G : ∀ p, ℕ → AddSubgroup (N p)}
    (e : ∀ p, FilteredEquiv (F p) (G p)) :
    FilteredEquiv (productLayers F) (productLayers G) where
  equiv := {
    toFun := fun x p => (e p).equiv (x p)
    invFun := fun y p => (e p).equiv.symm (y p)
    left_inv := fun x => funext fun p => (e p).equiv.symm_apply_apply (x p)
    right_inv := fun y => funext fun p => (e p).equiv.apply_symm_apply (y p)
    map_add' := fun x y => funext fun p => map_add (e p).equiv (x p) (y p) }
  layer h x := forall_congr' fun p => (e p).layer h (x p)

end Q473Plus

