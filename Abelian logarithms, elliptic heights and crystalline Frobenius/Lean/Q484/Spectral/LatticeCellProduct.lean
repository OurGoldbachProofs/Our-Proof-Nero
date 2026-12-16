import Q484.Spectral.LatticeCopy

namespace Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] LatticePorts.positive

abbrev LatticeCell (r R : ℕ) := Fin (R ^ 3) × (Fin r → Fin R)

variable {r R : ℕ} {g : Fin r → ℝ} {A : Type*} (D : A → LatticePorts r R g)

def cellCheck {sites : Finset (Fin r)} {j : Fin r} (hj : j ∈ sites)
    (o : Fin r → Fin R) : ↥(reachedChecks R sites) :=
  ⟨checkAt j o, Finset.mem_biUnion.mpr
    ⟨j, hj, Finset.mem_image.mpr ⟨o, Finset.mem_univ _, rfl⟩⟩⟩

theorem copiedLeg_cell (internal : latticeInputs D) (word : latticeWords D)
    (a : A) (k : Fin (R ^ 3)) (o : Fin r → Fin R)
    (j : ↥((D a).sites.erase (D a).star)) :
    latticeCopiedLegs D internal word a k (cellCheck (Finset.mem_erase.mp j.property).2 o) j =
      word a k (cellCheck (D a).mem o) := by
  unfold latticeCopiedLegs latticeSource
  split
  · have hex : ∃ b : Fin r → Fin R, checkAt j.val b = checkAt j.val o := ⟨o, rfl⟩
    have he : Classical.choose hex = o := by
      funext i
      exact Fin.ext (Nat.add_right_cancel (congrFun (Classical.choose_spec hex) i))
    exact congrArg (fun b => word a k (cellCheck (D a).mem b)) he
  · rename_i h
    exact False.elim (h (Finset.mem_image.mpr ⟨o, Finset.mem_univ _, rfl⟩))

theorem copiedLeg_free (internal : latticeInputs D) (word : latticeWords D)
    (a : A) (k : Fin (R ^ 3)) (j : ↥((D a).sites.erase (D a).star))
    (y : ↥(freeChecks R (D a).sites j.val)) :
    latticeCopiedLegs D internal word a k ⟨y.val, (Finset.mem_sdiff.mp y.property).1⟩ j =
      internal a k j y := by
  unfold latticeCopiedLegs latticeSource
  split
  · rename_i h
    exact False.elim ((Finset.mem_sdiff.mp y.property).2 h)
  · rfl

variable [Fintype A]

/-- The ideal cell is the product of its shared-index copy tensors. -/
def latticeCellY (word : latticeWords D) (legs : latticeLegs D) (t : LatticeCell r R) : ℂ :=
  ∏ a, ∏ j : ↥((D a).sites.erase (D a).star),
    portGate (legs a t.1 (cellCheck (Finset.mem_erase.mp j.property).2 t.2) j =
      word a t.1 (cellCheck (D a).mem t.2))

def latticeFreeProduct (internal : latticeInputs D) (legs : latticeLegs D) : ℂ :=
  ∏ a, ∏ k, ∏ j : ↥((D a).sites.erase (D a).star),
    ∏ y : ↥(freeChecks R (D a).sites j.val),
      portGate (legs a k ⟨y.val, (Finset.mem_sdiff.mp y.property).1⟩ j = internal a k j y)

private theorem gate_and (p q : Prop) : portGate (p ∧ q) = portGate p * portGate q := by
  by_cases h : p <;> simp [portGate, h]

theorem latticeCopyProduct_cells (internal : latticeInputs D) (word : latticeWords D)
    (legs : latticeLegs D) :
    latticeCopyProduct D internal word legs =
      latticeFreeProduct D internal legs * ∏ t, latticeCellY D word legs t := by
  rw [latticeCopyProduct_eq]
  simp only [latticeFreeProduct, latticeCellY, prod_portGate]
  rw [← gate_and]
  apply congrArg portGate
  apply propext
  constructor
  · intro h
    subst legs
    exact ⟨fun a k j y => copiedLeg_free D internal word a k j y,
      fun t a j => copiedLeg_cell D internal word a t.1 t.2 j⟩
  · rintro ⟨hf, hc⟩
    funext a k y j
    by_cases h : y.val ∈ suppliedChecks R j.val
    · obtain ⟨o, _, ho⟩ := Finset.mem_image.mp h
      have hy : y = cellCheck (Finset.mem_erase.mp j.property).2 o := Subtype.ext ho.symm
      rw [hy, copiedLeg_cell]
      exact hc (k, o) a j
    · let z : ↥(freeChecks R (D a).sites j.val) :=
        ⟨y.val, Finset.mem_sdiff.mpr ⟨y.property, h⟩⟩
      exact (hf a k j z).trans (copiedLeg_free D internal word a k j z).symm

theorem latticeCopyProduct_split (internal : latticeInputs D) (word : latticeWords D)
    (legs : latticeLegs D) {N : ℕ} (e : Fin (R * N) ≃ LatticeCell r R)
    (E Z G : Fin (R * N) → ℝ)
    (h : ∀ j, latticeCellY D word legs (e j) = ((E j + (Z j + G j) : ℝ) : ℂ)) :
    latticeCopyProduct D internal word legs = latticeFreeProduct D internal legs *
      ((∏ j, (E j + (Z j + G j)) : ℝ) : ℂ) := by
  rw [latticeCopyProduct_cells, ← Equiv.prod_comp e (latticeCellY D word legs),
    Complex.ofReal_prod]
  exact congrArg (fun x => latticeFreeProduct D internal legs * x)
    (Finset.prod_congr rfl (fun j _ => h j))

end
end Q484.Spectral
