import Q484.Spectral.LatticeActualSupport

namespace Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R : ℕ} {J : Type} (P : J → FixedPorts r R)
  {g : Fin r → ℝ} (c : PortChoice P g)

abbrev latticeBoundary :=
  ∀ a : J, Fin (R^3) → ∀ j : ↥(P a).sites,
    ↥(freeChecks R (P a).sites j.val) → ZMod (P a).m

def boundarySymbols (b : latticeBoundary P) : PortSymbols P :=
  fun a k y j =>
    if hj : j ∈ (P a).sites then
      if hy : y ∈ freeChecks R (P a).sites j then b a k ⟨j,hj⟩ ⟨y,hy⟩ else 0
    else 0

def joinBoundary (x : latticeOutputs (chamberPorts P c))
    (y : latticeInputs (chamberPorts P c)) : latticeBoundary P :=
  fun a k j z =>
    if hj : j.val = c.star a then x a k (hj ▸ z : ↥(freeChecks R (P a).sites (c.star a)))
    else y a k ⟨j.val,Finset.mem_erase.mpr ⟨hj,j.property⟩⟩ z

theorem boundarySymbols_at (b : latticeBoundary P) (a : J) (k : Fin (R^3))
    (j : ↥(P a).sites) (z : ↥(freeChecks R (P a).sites j.val)) :
    boundarySymbols P b a k z.val j.val = b a k j z := by
  unfold boundarySymbols
  rw [dif_pos j.property, dif_pos z.property]

def latticeBoundaryEquiv :
    latticeBoundary P ≃ latticeOutputs (chamberPorts P c) × latticeInputs (chamberPorts P c) where
  toFun b := (chamberOutput P c (boundarySymbols P b), chamberInput P c (boundarySymbols P b))
  invFun p := joinBoundary P c p.1 p.2
  left_inv b := by
    funext a k j z
    change joinBoundary P c _ _ a k j z = _
    rcases j with ⟨j,hj⟩
    by_cases hj' : j = c.star a
    · subst j
      simp only [joinBoundary, dif_pos rfl, chamberOutput]
      exact boundarySymbols_at P b a k ⟨_,hj⟩ z
    · simp only [joinBoundary, dif_neg hj', chamberInput]
      exact boundarySymbols_at P b a k ⟨_,hj⟩ z
  right_inv p := by
    apply Prod.ext
    · funext a k z
      change boundarySymbols P (joinBoundary P c p.1 p.2) a k z.val (c.star a) = _
      rw [boundarySymbols_at P _ a k ⟨_,c.mem a⟩ z]
      simp [joinBoundary]
    · funext a k j z
      change boundarySymbols P (joinBoundary P c p.1 p.2) a k z.val j.val = _
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp j.property
      rw [boundarySymbols_at P _ a k ⟨_,hm⟩ z]
      simp [joinBoundary,hne]

end
end Q484.Spectral
