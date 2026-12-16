import Q484.Curve.StollPrincipal

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry TopologicalSpace
noncomputable section
set_option maxHeartbeats 1200000

variable {k : Type} [Field k] [IsAlgClosed k]
    (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)
local notation "F" => C.left.functionField
variable [∀ x : (fieldSource k ⟶ C), IsDiscreteValuationRing (stollStalk C x)]
    (hxC : topologicalKrullDim C.left ≤ 1)
    (π : ∀ x : (fieldSource k ⟶ C), stollStalk C x) (irr : ∀ x, Irreducible (π x))

theorem stollCanonicalFrame (R : Pts →₀ ℤ) :
    ∃ a : Pts → Fˣ, (Set.range a).Finite ∧
      ∀ x, stollPrincipal C hxC π irr (a x) x = R x := by
  classical
  let u : Pts → Fˣ := fun x => Units.mk0 (algebraMap (stollStalk C x) F (π x)) (by
    intro h
    exact (irr x).ne_zero (IsFractionRing.injective (stollStalk C x) F (h.trans (map_zero _).symm)))
  let a : Pts → Fˣ := fun x => u x ^ R x
  refine ⟨a,?_,fun x => ?_⟩
  · apply ((R.support.finite_toSet.image a).insert 1).subset
    rintro _ ⟨x,rfl⟩
    by_cases h : R x = 0
    · exact Or.inl (by simp [a,h])
    · exact Or.inr ⟨x,Finsupp.mem_support_iff.mpr h,rfl⟩
  · have hn (n : ℕ) : stollPrincipal C hxC π irr (u x ^ n) x = n := by
      apply stollPrincipal_normalized C hxC π irr x 1 n
      simp [u]
    have hz := hn 0
    rw [pow_zero,Nat.cast_zero] at hz
    unfold a
    cases R x with
    | ofNat n => simpa using hn n
    | negSucc n =>
      rw [zpow_negSucc]
      have h := congrArg (fun D : Pts →₀ ℤ => D x)
        (stollPrincipal_mul C hxC π irr (u x ^ (n+1))⁻¹ (u x ^ (n+1)))
      simp only [inv_mul_cancel,Finsupp.add_apply,hz,hn] at h
      omega

end
end Q484.Curve
