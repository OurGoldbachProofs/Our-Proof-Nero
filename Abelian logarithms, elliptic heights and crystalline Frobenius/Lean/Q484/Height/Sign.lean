import Q484.Height.Regulator

namespace Q484.Height

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]

theorem independent_signs {x : Bool → L} (hx : AlgebraicIndependent K x)
    (negate : Bool → Bool) :
    AlgebraicIndependent K (fun t => if negate t then -x t else x t) := by
  let c : Bool → K := fun t => if negate t then -1 else 1
  have hc : ∀ t, c t ≠ 0 := by
    intro t
    cases h : negate t <;> simp [c, h]
  have e : (fun t => algebraMap K L (c t) * x t) =
      (fun t => if negate t then -x t else x t) := by
    funext t
    cases h : negate t <;> simp [c, h]
  rw [← e]
  exact jointScale x c hc hx

variable [Fintype ι] [DecidableEq ι] [Nonempty ι]

-- Lines 2424–2427. The arithmetic identification of these coordinates
-- with the de Rham regulator uses SW (4.4) separately.
theorem regulator_signed_independent (K : Type*) [Field K] [Algebra K L]
    (q : ι → L) (h : Sym2 ι → L) (hi : AlgebraicIndependent K (Sum.elim q h)) :
    AlgebraicIndependent K (fun t : Bool => if t then
      -dotProduct q ((Matrix.of fun i j => h s(i,j)).adjugate.mulVec q)
      else (Matrix.of fun i j => h s(i,j)).det) := by
  have hs := independent_signs (regulator_independent K q h hi) id
  convert hs using 1
  funext t
  cases t <;> rfl

end Q484.Height
