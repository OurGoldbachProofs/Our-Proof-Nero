import Q484.HeightGrid.AbsorbScalar
import Q484.HeightFull.ReceivingBatch

namespace Q484.HeightGrid
open Q484.Crystal Q484.Readout Q484.Tensor Q484.Division NumberField IsDedekindDomain MvPolynomial
noncomputable section
variable {I J F V : Type} [Field F] [CharZero F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (r : ℕ)

/-- Restore the scalar coefficient after taking the non-scalar words from a jet.
When the jet already specializes to the chart polynomial, no coefficient changes. -/
def chartWords (u : V → MarkParam I J) (D : MvPolynomial V F)
    (T : Word I J r → MvPolynomial (MarkParam I J) F) (w : Word I J r) :=
  T w + if w = (fun _ => .scalar) then
    rename u D - ∑ l, T l * C (pureCoordinates (2*r) (direction I J F) l) else 0

theorem chartWords_same (u : V → MarkParam I J) (D : MvPolynomial V F)
    (T : Word I J r → MvPolynomial (MarkParam I J) F)
    (h : rename u D = ∑ l, T l * C (pureCoordinates (2*r) (direction I J F) l)) :
    chartWords r u D T = T := by
  funext w
  simp [chartWords,h]

theorem chartWords_degree (u : V → MarkParam I J) (D : MvPolynomial V F)
    (T : Word I J r → MvPolynomial (MarkParam I J) F) {b : ℕ}
    (hd : D.totalDegree ≤ b) (ht : ∀ l, (T l).totalDegree ≤ b) (w : Word I J r) :
    (chartWords r u D T w).totalDegree ≤ b := by
  unfold chartWords
  refine (totalDegree_add _ _).trans (max_le (ht w) ?_)
  split
  · refine (totalDegree_sub _ _).trans (max_le ((totalDegree_rename_le _ _).trans hd) ?_)
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,Nat.add_zero]; exact ht l)
  · simp

theorem chartWords_eval {K : Type} [NormedField K] [CharZero K]
    (ρ : F →+* K) (z : MarkParam I J → K) (u : V → MarkParam I J)
    (D : MvPolynomial V F) (T : Word I J r → MvPolynomial (MarkParam I J) F) :
    eval (z ∘ u) (MvPolynomial.map ρ D) =
      ∑ w, eval z (MvPolynomial.map ρ (chartWords r u D T w)) *
        pureCoordinates (2*r) (direction I J K) w := by
  have hd : eval z (MvPolynomial.map ρ (rename u D)) =
      eval (z ∘ u) (MvPolynomial.map ρ D) := by
    induction D using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X p l hp => simp only [map_mul,hp,rename_X,map_X,eval_X,Function.comp_apply]
  have hc (l : Word I J r) : ρ (pureCoordinates (2*r) (direction I J F) l) =
      pureCoordinates (2*r) (direction I J K) l := by
    unfold pureCoordinates
    rw [map_prod]
    refine Finset.prod_congr rfl ?_
    intro i _
    rw [← direction_cast (K := F), ← direction_cast (K := K), map_ratCast]
  refine (absorbScalar_eq r _ (fun w => eval z (MvPolynomial.map ρ (T w)))).trans ?_
  refine Finset.sum_congr rfl ?_
  intro w _
  unfold chartWords absorbScalar
  split <;> simp only [map_zero,map_add,map_sub,map_sum,map_mul,map_C,eval_C,hc,hd]

end
end Q484.HeightGrid
