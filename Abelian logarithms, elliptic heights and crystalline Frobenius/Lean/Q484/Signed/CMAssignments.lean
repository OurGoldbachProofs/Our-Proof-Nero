import Mathlib

namespace Q484.Signed

variable {ι K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- All marked basis points and unordered sums, including doubles. -/
def cmMark (v : ι → V) : ι ⊕ Sym2 ι → V :=
  Sum.elim v (Sym2.lift ⟨fun i j => v i + v j, fun i j => add_comm (v i) (v j)⟩)

private theorem cmMark_ne_sum {v : ι → V} (hv : LinearIndependent K v)
    (i j k : ι) : v i ≠ v j + v k := by
  classical
  intro he
  have hin : Function.Injective (Finsupp.linearCombination K v) := hv
  have hh : Finsupp.single i (1 : K) = Finsupp.single j 1 + Finsupp.single k 1 :=
    hin (by simp [he])
  have hh' := congrArg (Finsupp.linearCombination K (fun _ : ι => (1 : K))) hh
  simp at hh'

private theorem cmMark_pair {v : ι → V} (hv : LinearIndependent K v)
    (i j k l : ι) (he : v i + v j = v k + v l) : s(i,j) = s(k,l) := by
  classical
  by_cases hik : i = k
  · subst k
    rw [hv.injective (add_left_cancel he)]
  by_cases hil : i = l
  · subst l
    rw [add_comm (v k)] at he
    rw [hv.injective (add_left_cancel he)]
    exact Sym2.eq_swap
  have hin : Function.Injective (Finsupp.linearCombination K v) := hv
  have hh : Finsupp.single i (1 : K) + Finsupp.single j 1 =
      Finsupp.single k 1 + Finsupp.single l 1 := hin (by simp [he])
  have h := DFunLike.congr_fun hh i
  by_cases hji : j = i
  · subst j
    simp [Ne.symm hik, Ne.symm hil] at h
  · simp [Ne.symm hik, Ne.symm hil, hji] at h

/-- Lines 3839–3850. Apply to the images in the tensor product with ℚ
after removing torsion. No separate choice is needed for reversed pairs. -/
theorem cmMark_injective {v : ι → V} (hv : LinearIndependent K v) :
    Function.Injective (cmMark v) := by
  rintro (i | a) (j | b) he
  · exact congrArg Sum.inl (hv.injective he)
  · induction b using Sym2.ind with
    | _ j k => exact (cmMark_ne_sum hv i j k he).elim
  · induction a using Sym2.ind with
    | _ i k => exact (cmMark_ne_sum hv j i k he.symm).elim
  · induction a using Sym2.ind with
    | _ i j =>
      induction b using Sym2.ind with
      | _ k l => exact congrArg Sum.inr (cmMark_pair hv i j k l he)

theorem cmMark_extend {v : ι → V} (hv : LinearIndependent K v)
    {D : Type*} (d : ι ⊕ Sym2 ι → D) (defaultValue : D) :
    ∃ f : V → D, ∀ a, f (cmMark v a) = d a := by
  refine ⟨Function.extend (cmMark v) d (fun _ => defaultValue), ?_⟩
  intro a
  exact (cmMark_injective hv).extend_apply _ _ _

end Q484.Signed
