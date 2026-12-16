import Q484.Crystal.DistinctQuadratic

namespace Q484.Crystal
open Polynomial Module
noncomputable section

def quadraticPoly (d : ℤ) : ℚ[X] := X^2 - C (d : ℚ)

theorem quadraticPoly_degree (d : ℤ) : (quadraticPoly d).natDegree = 2 := by
  unfold quadraticPoly
  rw [natDegree_X_pow_sub_C]

theorem quadraticPoly_irreducible (d : ℤ) (hd : d < 0) :
    Irreducible (quadraticPoly d) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [quadraticPoly_degree]
    decide
  · intro q h
    have he : q^2 = (d : ℚ) := by
      simpa [Polynomial.IsRoot, quadraticPoly, sub_eq_zero] using h
    exact (not_lt_of_ge (sq_nonneg q)) (he.trans_lt (by exact_mod_cast hd))

def quadraticField (d : {d : ℤ // d < 0}) := AdjoinRoot (quadraticPoly d.val)

instance quadraticField_field (d : {d : ℤ // d < 0}) : Field (quadraticField d) := by
  letI : Fact (Irreducible (quadraticPoly d.val)) :=
    ⟨quadraticPoly_irreducible d.val d.property⟩
  unfold quadraticField
  infer_instance

instance quadraticField_algebra (d : {d : ℤ // d < 0}) : Algebra ℚ (quadraticField d) :=
  inferInstanceAs (Algebra ℚ (AdjoinRoot (quadraticPoly d.val)))

def quadraticRoot (d : {d : ℤ // d < 0}) : quadraticField d :=
  AdjoinRoot.root (quadraticPoly d.val)

theorem quadraticField_degree (d : {d : ℤ // d < 0}) :
    finrank ℚ (quadraticField d) = 2 := by
  let p := AdjoinRoot.powerBasis (quadraticPoly_irreducible d.val d.property).ne_zero
  exact p.finrank.trans ((AdjoinRoot.powerBasis_dim _).trans (quadraticPoly_degree _))

theorem quadraticRoot_sq (d : {d : ℤ // d < 0}) :
    quadraticRoot d ^ 2 = algebraMap ℚ (quadraticField d) (d.val : ℚ) := by
  have h : aeval (quadraticRoot d) (quadraticPoly d.val) = 0 := by
    unfold quadraticRoot quadraticField
    erw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  rw [quadraticPoly, map_sub, map_pow, aeval_X, aeval_C] at h
  exact sub_eq_zero.mp h

theorem quadraticRoot_irrational (d : {d : ℤ // d < 0}) (q : ℚ) :
    quadraticRoot d ≠ algebraMap ℚ (quadraticField d) q := by
  intro he
  have h := quadraticRoot_sq d
  rw [he, ← map_pow] at h
  have hq := (algebraMap ℚ (quadraticField d)).injective h
  exact (not_lt_of_ge (sq_nonneg q)) (hq.trans_lt (by exact_mod_cast d.property))

theorem quadraticFamily_distinct (d : ℕ → ℤ) (hd : ∀ n, d n < 0)
    (hs : ∀ m n, n < m → ¬ IsSquare ((d m : ℚ) / (d n : ℚ))) :
    Pairwise fun m n => IsEmpty (quadraticField ⟨d m,hd m⟩ ≃ₐ[ℚ]
      quadraticField ⟨d n,hd n⟩) := by
  have aux (m n : ℕ) (h : n < m) :=
    distinctQuadratic (quadraticField_degree ⟨d n,hd n⟩)
      (quadraticRoot ⟨d m,hd m⟩) (quadraticRoot ⟨d n,hd n⟩) (d m) (d n)
      (quadraticRoot_irrational _) (quadraticRoot_irrational _)
      (quadraticRoot_sq _) (quadraticRoot_sq _) (hs m n h)
  intro m n h
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨fun e => (aux n m h).false e.symm⟩
  · exact aux m n h

end
end Q484.Crystal
