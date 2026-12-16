import Mathlib

namespace Q484.Geometry

variable {A : Type*} [TopologicalSpace A]

/-- A continuous map preserving a set preserves its closure. -/
theorem mapsTo_closed_extension {S T : Set A} {f : A → A}
    (hf : Continuous f) (hT : IsClosed T) (h : Set.MapsTo f S T) :
    Set.MapsTo f (closure S) T :=
  closure_minimal (show S ⊆ f ⁻¹' T from h) (hT.preimage hf)

variable [AddCommGroup A]

/-- Zariski closure on points (paper, line 3987). Only translation by
a fixed point and inversion need to be continuous. -/
def pointClosure (H : AddSubgroup A)
    (translate : ∀ a : A, Continuous (fun x : A => a + x))
    (invert : Continuous (fun x : A => -x)) : AddSubgroup A where
  carrier := closure (H : Set A)
  zero_mem' := subset_closure H.zero_mem
  neg_mem' := by
    intro x hx
    exact mapsTo_closed_extension (S := (H : Set A)) invert isClosed_closure
      (fun _ hy => subset_closure (H.neg_mem hy)) hx
  add_mem' := by
    intro x y hx hy
    refine mapsTo_closed_extension (S := (H : Set A)) (translate x)
      isClosed_closure ?_ hy
    intro z hz
    change x + z ∈ closure (H : Set A)
    rw [add_comm]
    exact mapsTo_closed_extension (S := (H : Set A)) (translate z)
      isClosed_closure (fun _ hw => subset_closure (H.add_mem hz hw)) hx

theorem pointClosure_eq_top_iff (H : AddSubgroup A)
    (translate : ∀ a : A, Continuous (fun x : A => a + x))
    (invert : Continuous (fun x : A => -x)) :
    pointClosure H translate invert = ⊤ ↔ Dense (H : Set A) := by
  constructor
  · intro h x
    change x ∈ pointClosure H translate invert
    rw [h]
    exact AddSubgroup.mem_top x
  · intro h
    exact top_unique (fun x _ => h x)

end Q484.Geometry
