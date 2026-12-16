import Q484.Spectral.LatticeSignedSum
import Q484.Spectral.LatticeLocations

namespace Q484.Tensor
open Q484.Spectral
open scoped Classical
noncomputable section
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g)

/-- A location has internal boundary values only on its free incidences.
At each reached check the word and all nonstar legs are present. -/
abbrev latticeLocalInputs (y : ↥(latticeLocations P)) :=
  ∀ a : J, Fin (R^3) → y.val ∈ reachedChecks R (P a).sites →
    ((∀ j : ↥((P a).sites.erase (c.star a)),
      y.val ∈ freeChecks R (P a).sites j.val → ZMod (P a).m) ×
      ZMod (P a).m × (↥((P a).sites.erase (c.star a)) → ZMod (P a).m))

def latticeReachedLocation (a : J) (y : ↥(reachedChecks R (P a).sites)) :
    ↥(latticeLocations P) :=
  ⟨y.val, Finset.mem_union.mpr (.inl (Finset.mem_biUnion.mpr
    ⟨a, Finset.mem_univ _, y.property⟩))⟩

def latticeLocalEquiv :
    latticeFillings (chamberPorts P c) ≃ ∀ y, latticeLocalInputs c y where
  toFun i y a k h :=
    (fun j hj => i.1 a k j ⟨y.val,hj⟩,
      i.2.1 a k ⟨y.val,h⟩, i.2.2 a k ⟨y.val,h⟩)
  invFun f :=
    (fun a k j y =>
      (f (latticeFreeLocation P a ⟨j.val,(Finset.mem_erase.mp j.property).2⟩ y)
        a k (Finset.mem_sdiff.mp y.property).1).1 j y.property,
     fun a k y => (f (latticeReachedLocation (P := P) a y) a k y.property).2.1,
     fun a k y => (f (latticeReachedLocation (P := P) a y) a k y.property).2.2)
  left_inv _ := by rfl
  right_inv _ := by rfl

instance latticeLocalInputsFintype (y : ↥(latticeLocations P)) :
    Fintype (latticeLocalInputs c y) := by
  let z : ∀ y, latticeLocalInputs c y :=
    fun _ _ _ _ => (fun _ _ => 0, 0, fun _ => 0)
  refine Fintype.ofInjective (fun v : latticeLocalInputs c y =>
    (latticeLocalEquiv c).symm (Function.update z y v)) ?_
  intro v w h
  have he := (latticeLocalEquiv c).symm.injective h
  simpa using congrFun he y

theorem latticeLocalSum {K : Type*} [AddCommMonoid K]
    (F : latticeFillings (chamberPorts P c) → K) :
    ∑ i, F i = ∑ f : ∀ y, latticeLocalInputs c y, F ((latticeLocalEquiv c).symm f) :=
  ((latticeLocalEquiv c).symm.sum_comp F).symm

theorem latticeLocalFactor {K : Type*} [CommSemiring K]
    (F : ∀ y, latticeLocalInputs c y → K) :
    (∑ i : latticeFillings (chamberPorts P c), ∏ y, F y (latticeLocalEquiv c i y)) =
      ∏ y, ∑ v, F y v := by
  rw [Fintype.prod_sum (κ := latticeLocalInputs c) F]
  exact Equiv.sum_comp (latticeLocalEquiv c)
    (fun f : ∀ y, latticeLocalInputs c y => ∏ y, F y (f y))

end
end Q484.Tensor
