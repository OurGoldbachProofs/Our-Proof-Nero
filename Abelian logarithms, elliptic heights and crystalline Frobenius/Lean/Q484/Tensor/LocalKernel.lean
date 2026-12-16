import Q484.Spectral.OrdinarySystem
namespace Q484.Tensor
open Q484.Spectral
open scoped Classical
noncomputable section
variable {S : Type} [Fintype S] {D E A : S → Type}
  [∀ s, Fintype (D s)] [∀ s, Fintype (E s)] [∀ s, Fintype (A s)]

theorem localReadValue (P : OrdinarySystem S)
    (read : ∀ s, A s → E s) (V : (∀ s, E s) → ℂ) :
    P.value A (fun i => V (fun s => read s (i s))) ≤ P.value E V := by
  let M : ∀ s, Matrix (A s) (E s) ℂ := fun s x y => if y = read s x then 1 else 0
  have h : contractSites M V = fun i => V (fun s => read s (i s)) := by
    funext i
    unfold contractSites
    rw [Finset.sum_eq_single (fun s => read s (i s))]
    · simp [M]
    · intro y _ hy
      obtain ⟨s,hs⟩ := Function.ne_iff.mp hy
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (show M s (i s) (y s) = 0 from if_neg hs), zero_mul]
    · simp
  rw [← h]
  exact P.mono A E M V

theorem localKernelValue {I : Type} [Fintype I] (P : OrdinarySystem S)
    (e : I ≃ (∀ s, A s)) (read : ∀ s, A s → E s)
    (K : ∀ s, D s → A s → ℂ) (V : (∀ s, E s) → ℂ) :
    P.value D (fun x => ∑ i : I, (∏ s, K s (x s) (e i s)) *
      V (fun s => read s (e i s))) ≤ P.value E V := by
  let M : ∀ s, Matrix (D s) (A s) ℂ := fun s => Matrix.of (K s)
  have h := (P.mono D A M (fun i => V (fun s => read s (i s)))).trans
    (localReadValue P read V)
  refine le_trans (le_of_eq (congrArg (P.value D) ?_)) h
  funext x
  exact e.sum_comp (fun i => (∏ s, K s (x s) (i s)) * V (fun s => read s (i s)))
end
end Q484.Tensor
