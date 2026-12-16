import Q473Plus.Effect.ArraySearch
namespace Q473Plus.Effect
variable {K I N : Type} [Field K] [Fintype I] [DecidableEq K] [DecidableEq N]
    [CharZero K] [Encodable I] [Encodable N] [Algebra.IsAlgebraic ℤ K] [DecidableEq I]

def codeCoeff (k i : ℕ) : ℤ :=
  if h : i < k.unpair.1+1 then
    (Encodable.decode (α := Fin (k.unpair.1+1) → ℤ) k.unpair.2).getD 0 ⟨i,h⟩
  else 0

def scaledArray (p : I → MvPolynomial N K) :
    {u : ℤ × (I → (N →₀ ℕ) → ℕ) // u.1 ≠ 0 ∧ ∀ i,
      ∀ s ∈ (MvPolynomial.C (u.1 : K) * p i).support,
      (MvPolynomial.C (u.1 : K) * p i).coeff s ^ ((u.2 i s).unpair.1+1) =
        ∑ j ∈ Finset.range ((u.2 i s).unpair.1+1),
          (codeCoeff (u.2 i s) j : K) * (MvPolynomial.C (u.1 : K) * p i).coeff s ^ j} := by
  let hit := arraySearch p
  let g := fun i s => if h : s ∈ (p i).support then hit.val.2 ⟨i,⟨s,h⟩⟩ else 0
  refine ⟨(hit.val.1,g),hit.property.1,?_⟩
  intro i s hs
  have h : s ∈ (p i).support := by
    rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_C_mul] at hs
    exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hs)
  simp only [MvPolynomial.coeff_C_mul,g,dif_pos h]
  exact hit.property.2 i ⟨s,h⟩
end Q473Plus.Effect
