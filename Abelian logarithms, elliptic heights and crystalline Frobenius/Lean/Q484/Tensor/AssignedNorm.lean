import Q484.Tensor.AssignedFactorsWide
import Q484.Spectral.EntryRound
namespace Q484.Tensor
open Q484.Upper Q484.Spectral Q484.Criterion Polynomial
open scoped Matrix.Norms.Operator
noncomputable section

variable {Ω κ : Type} [Fintype Ω] [DecidableEq Ω] [Fintype κ] [DecidableEq κ]
  {s d t : ℕ} {A ρ : Ω → ℕ} {I H : Ω → Type}
  [∀ i, Fintype (I i)] [∀ i, Fintype (H i)]
  [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (H i)]

set_option maxHeartbeats 2400000 in
theorem assignedNorm
    (c : (i : Ω) → Fin s → Fin 2 → Fin (A i) → Matrix (H i) (H i) GaussianInt[X])
    (P : (i : Ω) → Fin s → Fin 2 → Matrix (Fin (A i) × (I i × H i)) (Fin (ρ i)) GaussianInt[X])
    (Q : (i : Ω) → Fin s → Fin 2 → Matrix (Fin (ρ i)) (Fin (A i) × (I i × H i)) GaussianInt[X])
    (L : (i : Ω) → Matrix (EndIndex s d) (Fin (A i) × (I i × H i)) GaussianInt[X])
    (R : (i : Ω) → Matrix (Fin (A i) × (I i × H i)) (EndIndex s d) GaussianInt[X])
    (l m r : Ω → ℕ) (bits : ℕ)
    (T : Ω → Entry s d → ℂ)
    (left : (i : Ω) → Entry s d → Matrix Unit (Fin (A i) × (I i × H i)) ℂ)
    (right : (i : Ω) → Entry s d → Matrix (Fin (A i) × (I i × H i)) Unit ℂ)
    (U : (i : Ω) → Entry s d → ℕ → Matrix (Fin (A i) × (I i × H i)) (Fin (A i) × (I i × H i)) ℂ)
    (M B prec a δ : ℝ) :
    let S := fun i => assignedStation (c i) (P i) (Q i)
    let V := fun i (x : Entry s d) k => (S i (x.1 0) k).map (gaussianEval gaussianPlus (m i) 2)
    let Z := fun i => evaluatedEntry (S i) (L i) (R i) (l i) (m i) (r i)
    0 ≤ M → 0 ≤ prec → (∀ i, arrayNorm (T i) + 1 ≤ B) →
    (∀ i j, T i j = (left i j * (gaugeProduct (U i j) s * right i j)) () ()) →
    (∀ i j, ‖left i j‖ ≤ M) → 0 ≤ a →
    (Fintype.card (AssignedWidth A I H) : ℝ)*a ≤ (2 : ℝ)^(-(bits : ℝ)) →
    a ≤ (2 : ℝ)^(-(bits : ℝ)) →
    (∀ i j u v, ‖left i j u v - assignedRow (L i) (l i) j u v‖ ≤ a) →
    (∀ i j k, k < s → ‖U i j k‖ ≤ M ∧ ‖V i j k‖ ≤ M ∧
      ∀ u v, ‖U i j k u v - V i j k u v‖ ≤ a) →
    (∀ i j, ‖assignedCol (R i) (r i) j‖ ≤ M) →
    (∀ i j u v, ‖right i j u v - assignedCol (R i) (r i) j u v‖ ≤ a) →
    0 ≤ δ → ((s : ℝ)+2)*M^(s+1)*(2 : ℝ)^(-(bits : ℝ)) ≤ δ →
    Real.sqrt (Fintype.card (Entry s d))*δ ≤ (2 : ℝ)^(-prec) →
    ∀ i, arrayNorm (Z i) ≤ B := by
  intro S V Z hm hp ht hT ha hr hw hu he hs hy hx hd hbudget hδ i
  have width : (Fintype.card (Fin (A i) × (I i × H i)) : ℝ) * a ≤ (2 : ℝ)^(-(bits : ℝ)) := by
    refine (mul_le_mul_of_nonneg_right ?_ hr).trans hw
    exact_mod_cast Fintype.card_le_of_injective _ (widthInclusion A I H i).injective
  have hclose : arrayNorm (Z i - T i) ≤ 1 := by
    refine (arrayNorm_of_uniform_error _ _ δ hd ?_).trans
      (hδ.trans (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hp)))
    intro j
    have hZ : Z i j = (assignedRow (L i) (l i) j * (gaugeProduct (V i j) s *
        assignedCol (R i) (r i) j)) () () := by
      simp only [Z,evaluatedEntry,Matrix.mul_assoc]
      simp only [Matrix.mul_apply,Matrix.map_apply,assignedRow,assignedCol,Matrix.of_apply,V]
    rw [norm_sub_rev, hT, hZ]
    let steps := (List.range s).reverse.map (fun k => (U i j k, V i j k))
    have order (D : ℕ → Matrix (Fin (A i) × (I i × H i)) (Fin (A i) × (I i × H i)) ℂ)
        (n : ℕ) : ((List.range n).reverse.map D).prod = gaugeProduct D n := by
      induction n with
      | zero => simp [gaugeProduct]
      | succ n ih =>
        rw [gaugeProduct, ← ih]
        simp [List.range_succ]
    have h1 : (steps.map Prod.fst).prod = gaugeProduct (U i j) s := by
      simpa only [steps,List.map_map,Function.comp_def] using order (U i j) s
    have h2 : (steps.map Prod.snd).prod = gaugeProduct (V i j) s := by
      simpa only [steps,List.map_map,Function.comp_def] using order (V i j) s
    rw [← h1, ← h2]
    refine (scalar_op_error _ _).trans ((opRound_chain _ _ steps _ _ M
      ((2 : ℝ)^(-(bits : ℝ))) hm (by positivity) (ha i j)
      ((entry_op_error _ _ a hr (he i j)).trans width) ?_ (hy i j)
      ((entry_op_error _ _ a hr (hx i j)).trans (by simpa using hu))).trans ?_)
    · intro x h
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      obtain ⟨h₁,h₂,h₃⟩ := hs i j k (by simpa using hk)
      exact ⟨h₁,h₂,(entry_op_error _ _ a hr h₃).trans width⟩
    · simpa [steps] using hbudget
  have hadd := arrayNorm_add_le (T i) (Z i - T i)
  rw [show T i + (Z i - T i) = Z i by abel] at hadd
  exact hadd.trans ((add_le_add le_rfl hclose).trans (ht i))

end
end Q484.Tensor
