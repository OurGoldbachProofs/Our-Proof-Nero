import Q484.Spectral.DirectSum

namespace Q484.Spectral
noncomputable section
open scoped Classical

variable {S : Type*} [Fintype S] {D E : S → Type*}
  [∀ i, Fintype (D i)] [∀ i, Fintype (E i)]

/-- A projection uses Unit, a bit station uses Bool, and a missing
internal wire uses Unit as its matching index. -/
def matchingMaps (D E : S → Type*) (i : S) :
    Matrix (E i) (D i × (E i × D i)) ℂ :=
  fun b p => if p.2 = (b, p.1) then 1 else 0

def matchingSplit (D E : S → Type*) :
    ((∀ i, D i) × (∀ i, E i × D i)) ≃ (∀ i, D i × (E i × D i)) where
  toFun p i := (p.1 i, p.2 i)
  invFun y := (fun i => (y i).1, fun i => (y i).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Eliminate all local equalities at once, leaving exactly one free
index on each matched wire, with no dimension multiplier. -/
theorem matchingNetwork (T : (∀ i, D i × (E i × D i)) → ℂ) (out : ∀ i, E i) :
    contractSites (matchingMaps D E) T out =
      ∑ x : ∀ i, D i, T (fun i => (x i, (out i, x i))) := by
  unfold contractSites
  rw [← (matchingSplit D E).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (fun i => (out i, x i))]
  · simp [matchingSplit, matchingMaps]
  · intro z _ hz
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
    simp [matchingMaps, matchingSplit, hi]
  · simp

end
end Q484.Spectral
