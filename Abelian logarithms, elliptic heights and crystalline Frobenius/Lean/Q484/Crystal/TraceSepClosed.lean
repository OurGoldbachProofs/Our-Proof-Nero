import Mathlib

namespace Q484.Crystal

theorem trace_sep_closed (k : Type*) {L : Type*} [Field k] [Field L] [Algebra k L]
    [IsSepClosed L] (j : L) :
    IsSepClosed (separableClosure (IntermediateField.adjoin k {j}) L).toSubfield := by
  let F := IntermediateField.adjoin k ({j} : Set L)
  exact (IsSepClosed.separableClosure_eq_bot_iff (separableClosure F L) L).mp
    (separableClosure.separableClosure_eq_bot F L)

end Q484.Crystal
