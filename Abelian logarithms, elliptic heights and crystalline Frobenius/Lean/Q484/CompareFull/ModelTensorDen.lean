import Q484.CompareFull.MovingHeight

namespace Q484.CompareFull
open Q484.General MvPolynomial

/-- One positive denominator works for every integral node and every extension
of the coefficient field. -/
theorem modelTensorDen {k d : ℕ} {L Vars : Type} [Field L] [NumberField L]
    (tensor : (Fin k → Fin d) → MvPolynomial Vars L) :
    ∃ c₀ : ℕ, 0 < c₀ ∧ ∀ (K : Type) [Field K] [Algebra L K]
      (grid : Vars → ℤ) (j : Fin k → Fin d),
      (c₀:K) * eval (fun x => (grid x : K)) (MvPolynomial.map (algebraMap L K) (tensor j))
        ∈ (integralClosure ℤ K).toSubring := by
  classical
  let S := Finset.univ.biUnion (fun j => (tensor j).support)
  obtain ⟨c,b,hc,hd,_,ha⟩ := movingDirection_bounds
    (fun j (e : ↥S) => (tensor j).coeff e.val)
  refine ⟨c,hc,?_⟩
  intro K _ _ grid j
  have hcoeff := (movingHeightMap (algebraMap L K)
    (fun e : ↥S => (tensor j).coeff e.val) (hd j) (fun ψ => ha ψ j)).1
  rw [MvPolynomial.eval_eq, Finset.mul_sum,
    MvPolynomial.support_map_of_injective _ (algebraMap L K).injective]
  refine (integralClosure ℤ K).toSubring.sum_mem fun e he => ?_
  have he' : e ∈ S := Finset.mem_biUnion.mpr
    ⟨j, Finset.mem_univ _, he⟩
  rw [← mul_assoc, MvPolynomial.coeff_map]
  refine (integralClosure ℤ K).toSubring.mul_mem (hcoeff ⟨e,he'⟩) ?_
  refine (integralClosure ℤ K).toSubring.prod_mem fun x _ => ?_
  exact (integralClosure ℤ K).toSubring.pow_mem
    (by simpa using (integralClosure ℤ K).algebraMap_mem (grid x)) _

#print axioms modelTensorDen

/-- Use the same denominator for the original vector and all sampled vectors. -/
theorem modelTensorDenWith {k d : ℕ} {L Vars : Type} [Field L] [NumberField L]
    (tensor : (Fin k → Fin d) → MvPolynomial Vars L) (c : ℕ) (hc : 0 < c) :
    ∃ c₀ : ℕ, 0 < c₀ ∧ ∀ (K : Type) [Field K] [Algebra L K],
      (∀ x : K, (c:K)*x ∈ (integralClosure ℤ K).toSubring →
        (c₀:K)*x ∈ (integralClosure ℤ K).toSubring) ∧
      ∀ (grid : Vars → ℤ) (j : Fin k → Fin d),
      (c₀:K) * eval (fun x => (grid x : K)) (MvPolynomial.map (algebraMap L K) (tensor j))
        ∈ (integralClosure ℤ K).toSubring := by
  obtain ⟨a,ha,h⟩ := modelTensorDen tensor
  refine ⟨a*c, Nat.mul_pos ha hc, ?_⟩
  intro K _ _
  constructor
  · intro x hx
    rw [Nat.cast_mul, mul_assoc]
    exact (integralClosure ℤ K).toSubring.mul_mem ((integralClosure ℤ K).natCast_mem a) hx
  · intro grid j
    rw [Nat.mul_comm a c, Nat.cast_mul, mul_assoc]
    exact (integralClosure ℤ K).toSubring.mul_mem ((integralClosure ℤ K).natCast_mem c) (h K grid j)

#print axioms modelTensorDenWith
end Q484.CompareFull
