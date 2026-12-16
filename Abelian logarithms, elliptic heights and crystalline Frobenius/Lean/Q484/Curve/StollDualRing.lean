import Mathlib

namespace Q484.Curve
noncomputable section
variable {k R S : Type} [Field k] [CommRing R] [CommRing S]

def stollDualMap (f : R →+* S) : DualNumber R →+* DualNumber S where
  toFun a := (f a.fst, f a.snd)
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero f)
  map_one' := TrivSqZeroExt.ext (map_one f) (map_zero f)
  map_add' a b := TrivSqZeroExt.ext (map_add f _ _) (map_add f _ _)
  map_mul' a b := by
    refine TrivSqZeroExt.ext (map_mul f _ _) ?_
    change f (a.fst * b.snd + a.snd * b.fst) = f a.fst * f b.snd + f a.snd * f b.fst
    rw [map_add,map_mul,map_mul]

@[simp] theorem stollDualMap_fst (f : R →+* S) (z : DualNumber R) :
    (stollDualMap f z).fst = f z.fst := rfl

@[simp] theorem stollDualMap_snd (f : R →+* S) (z : DualNumber R) :
    (stollDualMap f z).snd = f z.snd := rfl

theorem stollDualMap_proj (f : R →+* S) :
    (TrivSqZeroExt.fstHom S S S).toRingHom.comp (stollDualMap f) =
      f.comp (TrivSqZeroExt.fstHom R R R).toRingHom := by
  apply RingHom.ext
  intro z
  rfl

theorem stollDualMap_base (f : R →+* S) (r : R) :
    stollDualMap f (algebraMap R (DualNumber R) r) =
      algebraMap S (DualNumber S) (f r) :=
  TrivSqZeroExt.ext rfl (map_zero f)

variable [Algebra k R]

def stollDualLift (D : Derivation k R R) : R →+* DualNumber R where
  toFun r := (r,D r)
  map_zero' := TrivSqZeroExt.ext rfl (map_zero D)
  map_one' := TrivSqZeroExt.ext rfl D.map_one_eq_zero
  map_add' a b := TrivSqZeroExt.ext rfl (map_add D a b)
  map_mul' a b := by
    refine TrivSqZeroExt.ext rfl ?_
    change D (a*b) = a * D b + D a * b
    rw [D.leibniz,smul_eq_mul,smul_eq_mul,mul_comm b]

@[simp] theorem stollDualLift_fst (D : Derivation k R R) (r : R) :
    (stollDualLift D r).fst = r := rfl

@[simp] theorem stollDualLift_snd (D : Derivation k R R) (r : R) :
    (stollDualLift D r).snd = D r := rfl

theorem stollDualLift_proj (D : Derivation k R R) :
    (TrivSqZeroExt.fstHom R R R).toRingHom.comp (stollDualLift D) = RingHom.id R := by
  apply RingHom.ext
  intro r
  rfl

@[simp] theorem stollDualLift_algebraMap (D : Derivation k R R) (c : k) :
    stollDualLift D (algebraMap k R c) = algebraMap k (DualNumber R) c :=
  TrivSqZeroExt.ext rfl (D.map_algebraMap c)

variable [Algebra k S]

theorem stollDualMap_algebraMap (f : R →+* S)
    (hf : ∀ c, f (algebraMap k R c) = algebraMap k S c) (c : k) :
    stollDualMap f (algebraMap k (DualNumber R) c) = algebraMap k (DualNumber S) c :=
  TrivSqZeroExt.ext (hf c) (map_zero f)

theorem stollDualLift_natural (D : Derivation k R R) (D' : Derivation k S S)
    (f : R →+* S) (h : ∀ r, f (D r) = D' (f r)) :
    (stollDualMap f).comp (stollDualLift D) = (stollDualLift D').comp f := by
  apply RingHom.ext
  intro r
  exact TrivSqZeroExt.ext rfl (h r)

end
end Q484.Curve
