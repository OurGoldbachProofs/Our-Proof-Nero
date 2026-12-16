import Q484.Spectral.SweepUniformSum
import Q484.Spectral.SweepFactor

namespace Q484.Spectral
open Finset Real
open scoped Classical
noncomputable section

variable {S I : Type} [Fintype S] [Fintype I] [DecidableEq I]

def sweepCellTensor (D : S → Type) (V : I → Fin 3 → (∀ s, D s) → ℂ)
    (x : I → Fin 3) : (∀ s, I → D s) → ℂ :=
  siteProduct (d := fun _ : I => D) (fun i => V i (x i))

theorem sweepCellSelector (P : OrdinarySystem S) (D : S → Type) [∀ s, Fintype (D s)]
    (V : I → Fin 3 → (∀ s, D s) → ℂ) (W : Finset (I → Fin 3))
    (p : Fin 3 → Fin (Fintype.card I + 1)) (a L M A : ℝ)
    (ha : 0 ≤ a) (hL : a ≤ L)
    (hw : ∀ x ∈ W, ∀ j, (univ.filter fun i => x i = j).card = (p j).val)
    (single : ∀ i j, V i j ≠ 0 →
      a * (log (P.value D (V i j)) / log 2) ≤ if j = 0 then M else A)
    (hn : ∑ x ∈ W, sweepCellTensor D V x ≠ 0) :
    a * (log (P.value (fun s => I → D s) (∑ x ∈ W, sweepCellTensor D V x)) / log 2) ≤
      ((p 0).val : ℝ) * M + ((p 1).val + (p 2).val : ℝ) * A +
        L * (log (W.card : ℝ) / log 2) := by
  have hne : W.Nonempty := by
    by_contra h
    simp [not_nonempty_iff_eq_empty.mp h] at hn
  letI : Nonempty ↥W := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  have eq : (∑ x : ↥W, sweepCellTensor D V x.val) = ∑ x ∈ W, sweepCellTensor D V x := by
    exact W.sum_attach (sweepCellTensor D V)
  rw [← eq] at hn ⊢
  rw [← Fintype.card_coe W]
  refine sweepUniformSum P (fun s => I → D s) (fun x : ↥W => sweepCellTensor D V x.val)
    a L _ ha hL hn ?_
  intro x hx
  have hp := zero_lt_one.trans_le (ordinary_one_le _ hx (P.value (fun s => I → D s))
    (P.value (fun _ => Unit)) (P.mono _ _) P.unit)
  unfold sweepCellTensor at hp ⊢
  rw [P.mult I (fun _ => D) (fun i => V i (x.val i))] at hp ⊢
  have ht := Finset.prod_ne_zero_iff.mp hp.ne'
  rw [Real.log_prod ht, Finset.sum_div, Finset.mul_sum]
  let f := fun j : Fin 3 => if j = 0 then M else A
  calc
    _ ≤ ∑ i, f (x.val i) := by
      refine sum_le_sum fun i hi => single i _ ?_
      intro e
      apply ht i hi
      rw [e, P.zero]
    _ = ∑ j : Fin 3, ∑ _i ∈ univ.filter (fun i => x.val i = j), f j := by
      have he : (∑ j : Fin 3, ∑ i ∈ univ.filter (fun i => x.val i = j), f (x.val i)) =
          ∑ i, f (x.val i) := sum_fiberwise_of_maps_to (fun i _ => mem_univ _) _
      rw [← he]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i hi =>
        congrArg f (mem_filter.mp hi).2
    _ = _ := by
      simp only [sum_const, hw x.val x.property, nsmul_eq_mul, Fin.sum_univ_three]
      norm_num [f]
      <;> ring

end
end Q484.Spectral
