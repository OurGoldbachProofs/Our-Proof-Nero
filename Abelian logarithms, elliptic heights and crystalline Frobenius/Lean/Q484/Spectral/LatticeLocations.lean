import Q484.Spectral.LatticeBoundaryEquiv

namespace Q484.Spectral
noncomputable section
open scoped Classical

variable {r R : ℕ} {J : Type} [Fintype J] (P : J → FixedPorts r R)

def latticeLocations : Finset (Fin r → ℕ) :=
  (Finset.univ.biUnion fun a => reachedChecks R (P a).sites) ∪
    Finset.univ.biUnion (suppliedChecks R)

def latticeLocation (o : Fin r → Fin R) (s : Fin r) : ↥(latticeLocations P) :=
  ⟨checkAt s o, Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
    ⟨s, Finset.mem_univ _, Finset.mem_image.mpr ⟨o, Finset.mem_univ _, rfl⟩⟩))⟩

def latticeFreeLocation (a : J) (j : ↥(P a).sites)
    (y : ↥(freeChecks R (P a).sites j.val)) : ↥(latticeLocations P) :=
  ⟨y.val, Finset.mem_union.mpr (.inl (Finset.mem_biUnion.mpr
    ⟨a, Finset.mem_univ _, (Finset.mem_sdiff.mp y.property).1⟩))⟩

abbrev latticeBoundaryAlphabet (y : ↥(latticeLocations P)) :=
  ∀ a : J, Fin (R^3) → ∀ j : ↥(P a).sites,
    y.val ∈ freeChecks R (P a).sites j.val → ZMod (P a).m

def latticeBoundaryEquivLocations :
    (∀ y, latticeBoundaryAlphabet P y) ≃ latticeBoundary P where
  toFun x a k j y := x (latticeFreeLocation P a j y) a k j y.property
  invFun b y a k j hy := b a k j ⟨y.val,hy⟩
  left_inv x := by funext y a k j hy; rfl
  right_inv b := by funext a k j y; rfl

end
end Q484.Spectral
