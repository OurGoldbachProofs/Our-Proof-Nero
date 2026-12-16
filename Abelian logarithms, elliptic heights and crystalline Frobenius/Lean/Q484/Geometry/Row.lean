import Mathlib

namespace Q484.Geometry

variable {ι P : Type*} [DecidableEq ι] [AddCommGroup P]

/-- Restrict an additive map to one factor of the product. -/
def rowComponent (f : (ι → P) →+ P) (i : ι) : P →+ P :=
  f.comp {
    toFun := fun x j => if i = j then x else 0
    map_zero' := by funext j; simp
    map_add' := by
      intro x y
      funext j
      by_cases h : i = j <;> simp [h] }

variable [Fintype ι]

theorem row_expansion (f : (ι → P) →+ P) (y : ι → P) :
    f y = ∑ i, rowComponent f i (y i) := by
  change f y = ∑ i, f (fun j => if i = j then y i else 0)
  rw [← map_sum]
  congr 1
  funext j
  rw [Finset.sum_apply]
  simp

/-- §11, lines 4160 and 4392. For a base-field morphism, the input on each
factor is the inclusion of its endomorphism into the rational endomorphism
algebra and compatibility of that action with rationalization. This gives
the row argument of Q484.Rank.component_eq_top_of_detector. -/
theorem row_of_components {D V : Type*} [DivisionRing D] [AddCommGroup V]
    [Module D V] (r : P →+ V) (maps : Set ((ι → P) →+ P))
    (components : ∀ f ∈ maps, ∀ i, ∃ d : D,
      (rowComponent f i ≠ 0 → d ≠ 0) ∧
      ∀ z, r (rowComponent f i z) = d • r z) :
    ∀ f ∈ maps, f ≠ 0 → ∃ c : ι → D, c ≠ 0 ∧
      ∀ y : ι → P, r (f y) = ∑ i, c i • r (y i) := by
  intro f hf hne
  choose c hc heval using components f hf
  refine ⟨c, ?_, ?_⟩
  · intro hz
    apply hne
    have hzero : ∀ i, rowComponent f i = 0 := by
      intro i
      by_contra hi
      exact hc i hi (congrFun hz i)
    apply AddMonoidHom.ext
    intro y
    rw [row_expansion f y]
    simp [hzero]
  · intro y
    rw [row_expansion f y, map_sum]
    exact Finset.sum_congr rfl (fun i _ => heval i (y i))

end Q484.Geometry
