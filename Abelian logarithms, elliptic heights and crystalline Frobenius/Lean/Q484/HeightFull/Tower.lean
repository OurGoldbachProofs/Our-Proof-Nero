import Q484.Height.WeierstrassAction

namespace Q484.Height
open WeierstrassCurve.Affine
noncomputable section

variable {K L I : Type*} [Field K] [Field L] [Algebra K L]
    [DecidableEq K] [DecidableEq L] (W : WeierstrassCurve.Affine K)
    (P : I → W.Point)
    (div : ∀ m : ℕ, 0 < m → Function.Surjective (fun a : Point (W.baseChange L) => m • a))

/-- A section of each multiplication map, iterated from the marked point.
No compatibility of the sections for different primes is required. -/
def markedDivisionTower (l : Nat.Primes) (k : ℕ) (j : I) : Point (W.baseChange L) :=
  Nat.rec (motive := fun _ => Point (W.baseChange L))
    ((div l.val l.property.pos (weierstrassBasePoint W L (P j))).choose)
    (fun _ x => (div l.val l.property.pos x).choose) k

theorem markedDivisionTower_start (l : Nat.Primes) (j : I) :
    l.val • markedDivisionTower W P div l 0 j = weierstrassBasePoint W L (P j) :=
  (div l.val l.property.pos (weierstrassBasePoint W L (P j))).choose_spec

theorem markedDivisionTower_step (l : Nat.Primes) (k : ℕ) (j : I) :
    l.val • markedDivisionTower W P div l (k+1) j = markedDivisionTower W P div l k j :=
  (div l.val l.property.pos (markedDivisionTower W P div l k j)).choose_spec

end
end Q484.Height
