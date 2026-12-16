import Q473Plus.Effect.ScaledArray
namespace Q473Plus.Effect
open Height MvPolynomial
variable {K I J N : Type} [Field K] [Fintype I] [Fintype J] [DecidableEq K] [DecidableEq N]
    [CharZero K] [Encodable I] [Encodable J] [Encodable N] [Algebra.IsAlgebraic ℤ K]
    [DecidableEq I] [DecidableEq J]

def coefficientCost (p : I × J → MvPolynomial N K) : ℕ :=
  let u := (scaledArray p).val
  arrayBound p (fun i s => (u.2 i s).unpair.1)
    (fun i s => codeCoeff (u.2 i s))

def computedThreshold (p : I × J → MvPolynomial N K) (a D r : ℕ) : ℤ :=
  negativeThreshold ((r : ℚ) * coefficientCost p / (2*a)) (D / (r : ℚ))

variable [AdmissibleAbsValues K] [Nonempty I] [Nonempty J] [Finite N] {a : ℕ}
set_option maxHeartbeats 300000 in
theorem computed_exceptional {X : Type*} [TopologicalSpace X] [PreirreducibleSpace X]
    (rational : X → Prop) (aux : Set X) (ca : IsClosed aux) (na : auxᶜ.Nonempty)
    (H : X → I → K) (T : X → J → K) (P : X → N → K)
    (ha : 0 < a) (p : I × J → MvPolynomial N K) (deg : ∀ i, (p i).IsHomogeneous a)
    (presentation : ∀ x ∉ aux, rational x → H x ≠ 0 ∧ T x ≠ 0 ∧
      ∃ s : K, s ≠ 0 ∧ ∀ i j, (p (i,j)).eval (P x) = s * (H x i * T x j ^ a))
    (D r : ℕ) (hd : 0 < D) (hr : 0 < r) (weight : totalWeight K = r)
    (E : Set X) (ce : IsClosed E) (ne : Eᶜ.Nonempty)
    (vojta : ∀ x ∉ E, rational x → logHeight (P x) - logHeight (T x) ≤
      (logHeight (P x) - logHeight (T x))/2 + Real.log D / r +
        computedThreshold p a D r) :
    IsClosed (aux ∪ E) ∧ (aux ∪ E)ᶜ.Nonempty ∧ {x | rational x} ⊆ aux ∪ E := by
  unfold computedThreshold coefficientCost at vojta
  generalize scaledArray p = hit at vojta
  have hz : (hit.val.1 : K) ≠ 0 := by exact_mod_cast hit.property.1
  have support (i : I × J) : (C (hit.val.1 : K) * p i).support = (p i).support := by
    ext s
    rw [mem_support_iff,mem_support_iff,coeff_C_mul,mul_ne_zero_iff]
    exact and_iff_right hz
  have cost : arrayBound p (fun i s => (hit.val.2 i s).unpair.1) (fun i s => codeCoeff (hit.val.2 i s)) = arrayBound (fun i => C (hit.val.1 : K) * p i)
      (fun i s => (hit.val.2 i s).unpair.1) (fun i s => codeCoeff (hit.val.2 i s)) := by
    unfold arrayBound
    simp_rw [support]
  rw [cost] at vojta
  refine array_exceptional rational aux ca na H T P ha (fun i => C (hit.val.1 : K) * p i)
    (fun i => (deg i).C_mul _) ?_
    (fun i s => (hit.val.2 i s).unpair.1) (fun i s => codeCoeff (hit.val.2 i s))
    hit.property.2 D r hd hr weight E ce ne vojta
  intro x hx hrx
  obtain ⟨hh,ht,s,hs,e⟩ := presentation x hx hrx
  refine ⟨hh,ht,(hit.val.1 : K)*s,mul_ne_zero hz hs,fun i j => ?_⟩
  rw [map_mul,eval_C,e,mul_assoc]
end Q473Plus.Effect
