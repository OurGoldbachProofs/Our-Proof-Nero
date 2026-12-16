import Q484.Curve.MultiFactorJoint

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj

theorem independentEndRows_of_linearIndependent
    {K J : Type} [Field K] [Fintype J] (A : J → AbelianVariety K)
    (r : J → ℕ) (x : ∀ j, Fin (r j) → (A j).points)
    {D V : J → Type*} [∀ j, DivisionRing (D j)] [∀ j, CharZero (D j)]
    [∀ j, AddCommGroup (V j)] [∀ j, Module (D j) (V j)]
    (v : ∀ j, (A j).points →+ V j)
    (c : ∀ j (f : (A j).variety ⟶ (A j).variety) [IsMonHom f], D j)
    (act : ∀ j (f : (A j).variety ⟶ (A j).variety) [IsMonHom f] (z : (A j).points),
      v j (geomPointHom (A j) (A j) f z) = c j f • v j z)
    (faithful : ∀ j (f g : (A j).variety ⟶ (A j).variety) [IsMonHom f] [IsMonHom g],
      c j f = c j g → geomPointHom (A j) (A j) f = geomPointHom (A j) (A j) g)
    (hi : ∀ j, LinearIndependent (D j) (fun i => v j (x j i))) :
    independentEndRows A r x := by
  intro j f g hf hg a ha he i
  have h := congrArg (v j) he
  simp only [map_sum, map_nsmul, act] at h
  have hz : a • (∑ k, (c j (f k) - c j (g k)) • v j (x j k)) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, smul_sub, Finset.smul_sum]
    exact sub_eq_zero.mpr h
  have heq := independent_row_of_multiple (hi j) (c := fun k => c j (f k) - c j (g k)) ha hz
  exact faithful j (f i) (g i) (sub_eq_zero.mp (congrFun heq i))

end Q484.Curve
