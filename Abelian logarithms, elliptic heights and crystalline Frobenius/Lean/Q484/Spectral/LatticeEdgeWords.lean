import Q484.Spectral.LatticeEdges
import Q484.Spectral.LatticeCopy

namespace Q484.Spectral
noncomputable section
open scoped Classical

variable {r R : ℕ} {A : Type} (P : A → FixedPorts r R)
    {g : Fin r → ℝ} (c : PortChoice P g)

abbrev latticeEdgeAssignment := ∀ e : LatticeEdge P, ZMod (P e.1).m

abbrev latticeStarPerm := ∀ a : A, Fin (R^3) → ↥(reachedChecks R (P a).sites) →
  Equiv.Perm (ZMod (P a).m)

variable (perm : latticeStarPerm P)

def latticeJoinEdges (w : latticeWords (chamberPorts P c))
    (l : latticeLegs (chamberPorts P c)) : latticeEdgeAssignment P :=
  fun e =>
    if h : e.2.2.2.val = c.star e.1 then
      (perm e.1 e.2.1 e.2.2.1).symm (w e.1 e.2.1 e.2.2.1)
    else l e.1 e.2.1 e.2.2.1 ⟨e.2.2.2.val, Finset.mem_erase.mpr ⟨h,e.2.2.2.property⟩⟩

def latticeEdgeWords : latticeEdgeAssignment P ≃
    latticeWords (chamberPorts P c) × latticeLegs (chamberPorts P c) where
  toFun F :=
    (fun a k y => perm a k y (F ⟨a,k,y,⟨c.star a,c.mem a⟩⟩),
     fun a k y j => F ⟨a,k,y,⟨j.val,(Finset.mem_erase.mp j.property).2⟩⟩)
  invFun p := latticeJoinEdges P c perm p.1 p.2
  left_inv F := by
    funext e
    rcases e with ⟨a,k,y,⟨j,hj⟩⟩
    by_cases h : j = c.star a
    · subst j
      simp [latticeJoinEdges]
    · simp [latticeJoinEdges, h]
  right_inv := by
    rintro ⟨w,l⟩
    apply Prod.ext
    · funext a k y
      simp [latticeJoinEdges]
    · funext a k y j
      have hj : j.val ≠ c.star a := (Finset.mem_erase.mp j.property).1
      simp [latticeJoinEdges, hj]

variable (F : latticeEdgeAssignment P)
    (w : latticeWords (chamberPorts P c)) (l : latticeLegs (chamberPorts P c))
    (a : A) (k : Fin (R^3)) (y : ↥(reachedChecks R (P a).sites))
    (j : ↥((P a).sites.erase (c.star a)))

@[simp] theorem latticeEdgeWords_star :
    (latticeEdgeWords P c perm F).1 a k y =
      perm a k y (F ⟨a,k,y,⟨c.star a,c.mem a⟩⟩) := rfl

@[simp] theorem latticeEdgeWords_leg :
    (latticeEdgeWords P c perm F).2 a k y j =
      F ⟨a,k,y,⟨j.val,(Finset.mem_erase.mp j.property).2⟩⟩ := rfl

@[simp] theorem latticeEdgeWords_symm_star :
    (latticeEdgeWords P c perm).symm (w,l) ⟨a,k,y,⟨c.star a,c.mem a⟩⟩ =
      (perm a k y).symm (w a k y) := by
  simp [latticeEdgeWords, latticeJoinEdges]

@[simp] theorem latticeEdgeWords_symm_leg :
    (latticeEdgeWords P c perm).symm (w,l)
      ⟨a,k,y,⟨j.val,(Finset.mem_erase.mp j.property).2⟩⟩ = l a k y j := by
  simp [latticeEdgeWords, latticeJoinEdges, (Finset.mem_erase.mp j.property).1]

end
end Q484.Spectral
