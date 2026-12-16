import Q484.Spectral.ActualStep

namespace Q484.Spectral
open Real
open scoped Classical
noncomputable section

variable {C K : Type}

def threeEdgeProduct (L : Matrix C C ℂ) (M : Matrix K K ℂ) (R : Matrix C C ℂ) :
    FourTensor (correctionSource C K) := fun y =>
  L (y (false,false)) (y (false,true)).1 *
  M (y (false,true)).2 (y (true,false)).1 *
  R (y (true,false)).2 (y (true,true))

theorem correctionWires_product [Fintype C] [Fintype K] :
    (correctionWires : FourTensor (correctionSource C K)) =
      threeEdgeProduct (Matrix.of wireEnd) (Matrix.of wireEnd) (Matrix.of wireEnd) := by
  funext y
  let a : C := y (false,false)
  let b : C := y (true,true)
  let k : K := (y (false,true)).2
  have eq : y = correctionBasis a b k ↔
      a = (y (false,true)).1 ∧ k = (y (true,false)).1 ∧ (y (true,false)).2 = b := by
    constructor
    · intro e
      have h₁ := congrFun e (false,true)
      have h₂ := congrFun e (true,false)
      exact ⟨(congrArg Prod.fst h₁).symm, (congrArg Prod.fst h₂).symm, congrArg Prod.snd h₂⟩
    · rintro ⟨h₁,h₂,h₃⟩
      funext i
      rcases i with ⟨_ | _, _ | _⟩
      · rfl
      · exact Prod.ext h₁.symm rfl
      · exact Prod.ext h₂.symm h₃
      · rfl
  unfold correctionWires
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single k]
      · change (if y = correctionBasis a b k then (1 : ℂ) else 0) =
          wireEnd a (y (false,true)).1 * wireEnd k (y (true,false)).1 *
            wireEnd (y (true,false)).2 b
        simp only [eq]
        unfold wireEnd
        split_ifs <;> norm_num <;> tauto
      · intro z _ hz
        exact ite_eq_right (fun e => hz (congrArg Prod.snd (congrFun e (false,true))).symm)
      · simp
    · intro z _ hz
      exact Finset.sum_eq_zero fun t _ => ite_eq_right (fun e => hz (congrFun e (true,true)).symm)
    · simp
  · intro z _ hz
    exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun w _ =>
      ite_eq_right (fun e => hz (congrFun e (false,false)).symm)
  · simp

/- Paper lines 4845–4852. The single-edge spectral axiom is used in
upper-bound form, so a wire of dimension zero requires no logarithm. -/
theorem correctionWireCost [Fintype C]
    (τ : ∀ r : ℕ, FourTensor (correctionSource C (Fin r)) → ℝ)
    (L R : Matrix C C ℂ → ℝ) (M : ∀ r : ℕ, Matrix (Fin r) (Fin r) ℂ → ℝ)
    (mul : ∀ r X Y Z, τ r (threeEdgeProduct X Y Z) = L X * M r Y * R Z)
    (a U ℓ c h : ℝ) (N : ℕ)
    (hc : (Fintype.card C : ℝ) ≤ exp (c * log 2))
    (hn : (N : ℝ) ≤ exp ((1+c+h-500*(log U/log 2))*log 2))
    (left : ∀ d : ℝ, (Fintype.card C : ℝ) ≤ exp d →
      L (Matrix.of wireEnd) ∈ Set.Icc 0 (exp ((U^20)⁻¹*d/a)))
    (right : ∀ d : ℝ, (Fintype.card C : ℝ) ≤ exp d →
      R (Matrix.of wireEnd) ∈ Set.Icc 0 (exp ((U^20)⁻¹*d/a)))
    (middle : ∀ (r : ℕ) (d : ℝ), (r : ℝ) ≤ exp d →
      M r (Matrix.of wireEnd) ∈ Set.Icc 0 (exp (ℓ*d/a))) :
    ∀ r ≤ N, τ r correctionWires ≤
      exp ((ℓ*(1+c+h-500*(log U/log 2))+2*(U^20)⁻¹*c)*log 2/a) := by
  intro r hr
  rw [correctionWires_product, mul]
  have hl := left _ hc
  have hm := middle r _ (le_trans (Nat.cast_le.mpr hr) hn)
  have hr' := right _ hc
  refine (mul_le_mul (mul_le_mul hl.2 hm.2 hm.1 (exp_pos _).le)
    hr'.2 hr'.1 (by positivity)).trans ?_
  rw [← exp_add, ← exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

end
end Q484.Spectral



