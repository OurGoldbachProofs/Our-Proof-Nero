import GapsSieveTenDiag
import GapsSieveTenExpand
import GapsSieveTenTail
import GapsSieveTenWeight
open Finset
namespace Gaps.Sieve
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem tensor_bound {ε : ℝ} (he : 0 < ε) :
    ∃ w : ℕ, ∀ W X : ℕ, ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ w < p) →
    (∀ p : ℕ, p.Prime → p ≤ X → p.Coprime W → p ∈ P) →
    ∀ f : ℕ → Finset ι → Finset ι → ℝ, (∀ p ∈ P, ∀ S T,
      |f p S T - if S=T then (((p:ℝ)-1)⁻¹)^S.card else 0| ≤ 32/(p:ℝ)^2) →
    (∑ d ∈ Fintype.piFinset (fun _ : ι => support W X),
      ∑ e ∈ Fintype.piFinset (fun _ : ι => support W X),
        |(∏ p ∈ P, f p (univ.filter fun i => p ∣ d i) (univ.filter fun i => p ∣ e i)) -
          if d=e then ∏ i, ((d i).totient:ℝ)⁻¹ else 0|) ≤ ε*(mass W X)^Fintype.card ι := by
  obtain ⟨w,tail⟩ := tensor_tail (C := 32 * 4^Fintype.card ι) (by positivity) he
  refine ⟨w,?_⟩
  intro W X P hp hP f err
  let A := Fintype.piFinset (fun _ : ι => support W X)
  have prime := fun p h => (hp p h).1
  have diag : ∀ d ∈ A, ∀ e ∈ A, ∀ D : Finset ℕ,
      (∏ p ∈ P \ D, ten_diag d e p) =
        if (fun i => eraseD D (d i)) = (fun i => eraseD D (e i))
        then ∏ i, ((eraseD D (d i)).totient : ℝ)⁻¹ else 0 := by
    intro d hd e he' D
    have a := Fintype.mem_piFinset.mp hd
    have b := Fintype.mem_piFinset.mp he'
    exact ten_diag_prod _ d e _ _
      (fun i => eraseD_eq_iff P D hP prime (a i) (b i))
      (eraseD_prod P D d hP prime a)
  let F := fun (d e : ι → ℕ) p => f p (univ.filter fun i => p ∣ d i) (univ.filter fun i => p ∣ e i)
  have massNN : 0 ≤ mass W X := by unfold mass; exact sum_nonneg (fun _ _ => by positivity)
  refine le_trans ?_ (ten_sum A P F ten_diag ((mass W X)^Fintype.card ι) (4^Fintype.card ι) ε
    (pow_nonneg massNN _)
    (fun _ _ _ _ p h => err p h _ _) ?_ (tail P (fun p h => (hp p h).2)))
  · apply le_of_eq
    apply sum_congr rfl
    intro d hd
    apply sum_congr rfl
    intro e he'
    have eq := diag d hd e he' ∅
    have h1 := fun i => eraseD_empty (Fintype.mem_piFinset.mp hd i)
    have h2 := fun i => eraseD_empty (Fintype.mem_piFinset.mp he' i)
    simp only [sdiff_empty,h1,h2] at eq
    rw [eq]
    <;> rfl
  · intro D
    refine le_trans ?_ (eraseD_weight_sum D W X ι)
    apply sum_le_sum
    intro d hd
    apply sum_le_sum
    intro e he'
    rw [diag d hd e he',abs_of_nonneg]
    split
    · exact prod_nonneg (fun _ _ => by positivity)
    · exact le_rfl

#print axioms tensor_bound
end
end Gaps.Sieve
