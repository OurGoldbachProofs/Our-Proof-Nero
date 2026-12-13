import GapsSieveHarmBase
open Finset
namespace Gaps.Sieve
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def ten_diag (d e : ι → ℕ) (p : ℕ) : ℝ :=
  if (univ.filter fun i => p ∣ d i) = (univ.filter fun i => p ∣ e i) then
    (((p:ℝ)-1)⁻¹)^(univ.filter fun i => p ∣ d i).card else 0

theorem ten_diag_prod (R : Finset ℕ) (d e : ι → ℕ)
    (x y : ι → ℕ)
    (eq : ∀ i, x i = y i ↔ ∀ p ∈ R, p ∣ d i ↔ p ∣ e i)
    (weight : (∏ p ∈ R, (1 / ((p:ℝ)-1)) ^ (univ.filter fun i => p ∣ d i).card) =
      ∏ i, ((x i).totient : ℝ)⁻¹) :
    (∏ p ∈ R, ten_diag d e p) = if x = y then ∏ i, ((x i).totient : ℝ)⁻¹ else 0 := by
  have test : ∀ p, (univ.filter fun i => p ∣ d i) = (univ.filter fun i => p ∣ e i) ↔
      ∀ i, p ∣ d i ↔ p ∣ e i := by
    intro p
    rw [Finset.ext_iff]
    simp
  split_ifs with h
  · rw [← weight]
    apply prod_congr rfl
    intro p hp
    rw [ten_diag, if_pos ((test p).mpr (fun i => (eq i).mp (congrFun h i) p hp)), one_div]
  · have fail : ¬ ∀ i, ∀ p ∈ R, p ∣ d i ↔ p ∣ e i :=
      fun z => h (funext (fun i => (eq i).mpr (z i)))
    obtain ⟨i,hi⟩ := not_forall.mp fail
    obtain ⟨p,hp⟩ := not_forall.mp hi
    obtain ⟨hp,hne⟩ := not_imp.mp hp
    apply prod_eq_zero hp
    exact if_neg (fun h' => hne ((test p).mp h' i))
#print axioms ten_diag_prod
end
end Gaps.Sieve
