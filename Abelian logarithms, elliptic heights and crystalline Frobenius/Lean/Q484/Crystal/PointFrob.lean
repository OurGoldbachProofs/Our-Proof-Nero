import Q484.Crystal.AffineChart

namespace Q484.Crystal
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
    (p a : ℕ) [Fact p.Prime] [CharP K p]

def residuePower (fixed : ∀ x : k, algebraMap k K x ^ (p ^ a) = algebraMap k K x) :
    K →ₐ[k] K where
  __ := iterateFrobenius K p a
  commutes' := fixed

open scoped Classical

variable (E : WeierstrassCurve.Affine k)
    (fixed : ∀ x : k, algebraMap k K x ^ (p ^ a) = algebraMap k K x)

include fixed

def pointFrob (fixed : ∀ x : k, algebraMap k K x ^ (p ^ a) = algebraMap k K x) :
    AddMonoid.End (E.baseChange K).toAffine.Point :=
  WeierstrassCurve.Affine.Point.map (W' := E) (residuePower p a fixed)

theorem pointFrob_stable (x : (E.baseChange K).toAffine.Point)
    (hx : x ∈ affineOpen (E.baseChange K).toAffine) :
    pointFrob p a E fixed x ∈ affineOpen (E.baseChange K).toAffine := by
  cases x with
  | zero => exact (hx rfl).elim
  | some x y h =>

    exact fun he => by cases he

theorem pointFrob_coords (x : (E.baseChange K).toAffine.Point)
    (hx : x ∈ affineOpen (E.baseChange K).toAffine) (l : Bool) :
    affineCoords (E.baseChange K).toAffine (pointFrob p a E fixed x) l =
      affineCoords (E.baseChange K).toAffine x l ^ (p ^ a) := by
  cases x with
  | zero => exact (hx rfl).elim
  | some x y h =>

    cases l <;> rfl

omit fixed in
theorem residuePower_fixed_of_card [Fintype k] (h : Fintype.card k = p ^ a)
    (x : k) : algebraMap k K x ^ (p ^ a) = algebraMap k K x := by
  rw [← h, ← map_pow, FiniteField.pow_card]

end
end Q484.Crystal
