import Q484.Curve.MultiFactorDescent

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj

theorem fixedIndependentEndRows_of_linearIndependent
    {K J : Type} [Field K] [Fintype J] (A : J → AbelianVariety K)
    (r : J → ℕ) (x : ∀ j, Fin (r j) → (A j).points)
    (G : Type*) [Group G] [∀ j, DistribMulAction G (A j).points]
    {D V : J → Type*} [∀ j, DivisionRing (D j)] [∀ j, CharZero (D j)]
    [∀ j, AddCommGroup (V j)] [∀ j, Module (D j) (V j)]
    (v : ∀ j, (A j).points →+ V j)
    (c : ∀ j (f : (A j).variety ⟶ (A j).variety) [IsMonHom f],
      (∀ (σ : G) t, geomPointHom (A j) (A j) f (σ • t) = σ • geomPointHom (A j) (A j) f t) → D j)
    (act : ∀ j (f : (A j).variety ⟶ (A j).variety) [IsMonHom f]
      (e : ∀ (σ : G) t, geomPointHom (A j) (A j) f (σ • t) = σ • geomPointHom (A j) (A j) f t)
      (z : (A j).points),
      v j (geomPointHom (A j) (A j) f z) = c j f e • v j z)
    (faithful : ∀ j (f g : (A j).variety ⟶ (A j).variety) [IsMonHom f] [IsMonHom g],
      ∀ (ef : ∀ (σ : G) t, geomPointHom (A j) (A j) f (σ • t) = σ • geomPointHom (A j) (A j) f t)
        (eg : ∀ (σ : G) t, geomPointHom (A j) (A j) g (σ • t) = σ • geomPointHom (A j) (A j) g t),
      c j f ef = c j g eg → geomPointHom (A j) (A j) f = geomPointHom (A j) (A j) g)
    (hi : ∀ j, LinearIndependent (D j) (fun i => v j (x j i))) :
    fixedIndependentEndRows A r x G := by
  intro j f g hf hg ef eg a ha he i
  have h := congrArg (v j) he
  simp only [map_sum, map_nsmul] at h
  simp_rw [fun i => act j (f i) (ef i), fun i => act j (g i) (eg i)] at h
  have hz : a • (∑ k, (c j (f k) (ef k) - c j (g k) (eg k)) • v j (x j k)) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, smul_sub, Finset.smul_sum]
    exact sub_eq_zero.mpr h
  have heq := independent_row_of_multiple (hi j) (c := fun k => c j (f k) (ef k) - c j (g k) (eg k)) ha hz
  exact faithful j (f i) (g i) (ef i) (eg i) (sub_eq_zero.mp (congrFun heq i))

end Q484.Curve
