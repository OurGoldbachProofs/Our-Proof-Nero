import Mathlib

namespace Q473Plus.Lie
open LieAlgebra LieSubalgebra

theorem root_span {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [IsKilling K L]
    (S : LieSubalgebra K L)
    (cover : ∀ h e f : L, IsSl2Triple h e f → e ∈ S ∧ f ∈ S) : S = ⊤ := by
  classical
  obtain ⟨x,hx⟩ := LieAlgebra.exists_isCartanSubalgebra_engel K L
  let H := engel K x
  let _ : H.IsCartanSubalgebra := hx
  let base := (LieAlgebra.IsKilling.rootSystem H).nonempty_base.some
  obtain ⟨B,-,-⟩ := LieAlgebra.exists_basis_of_base base
  apply top_unique
  rw [← B.span_ef,LieSubalgebra.lieSpan_le]
  rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
  · exact (cover _ _ _ (B.sl2 i)).1
  · exact (cover _ _ _ (B.sl2 i)).2

end Q473Plus.Lie
