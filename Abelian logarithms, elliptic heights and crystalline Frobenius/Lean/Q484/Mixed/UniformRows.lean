import Q484.Mixed.GlobalWeight
import Q484.Mixed.RowsWeight
import Q484.Mixed.RowCost

namespace Q484.Mixed
open Q484.Geometry NumberField
open scoped CategoryTheory.MonObj

theorem uniform_vector_rows {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (E : VectorExtension A) (T : Type)
    (R : E.points × Additive (T → Kˣ)) (i : T) :
    ∃ B : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      (s : Finset (FinitePlace F)) (I J : Type) (N : ℕ) (_ : 0 < N)
      (Q : vectorPoints E T F) (_ : N • Q = vectorMarked E T R)
      (label : (I → ZMod N) →+ vectorPoints E T F)
      (rows : Finset J) (hr : rows.Nonempty) (j : J → ℕ)
      (_ : ∀ r ∈ rows, j r ≤ N) (w : J → I → ZMod N),
      let y := fun r => (((j r • Q + label (w r)).2.toMul i) : F)
      (∑ v ∈ s, 1 / (Module.finrank ℚ F : ℝ) *
        rows.sup' hr (fun r => toricCost v.1 (y r))) +
      (∑ v : InfinitePlace F, (v.mult : ℝ) / (Module.finrank ℚ F : ℝ) *
        rows.sup' hr (fun r => toricCost v.1 (y r))) ≤ B := by
  obtain ⟨B,hB⟩ := global_weight_bound.{0,0} (R.2.toMul i)
  refine ⟨B, ?_⟩
  intro F _ _ _ s I J N hN Q hQ label rows hr j hj w y
  refine le_trans (toricCost_all_rows s rows hr hN j hj y
    (α := algebraMap K F (R.2.toMul i : K))
    ((map_ne_zero _).mpr (Units.ne_zero _)) ?_) (hB F s)
  intro r _
  have he := congrArg (fun u : Fˣ => (u : F))
    (vector_row_power E T R Q label hQ (j r) (w r) i)
  simp only [Units.val_pow_eq_pow_val] at he
  exact he

end Q484.Mixed



