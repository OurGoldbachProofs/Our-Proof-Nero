import Q473Plus.Exact.ColumnBasisGenerators
open Matrix Filter Topology
namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {N I J S : Type} [Fintype N] [DecidableEq N]
    [Fintype I] [Finite J] [Finite S] [DecidableEq I]

theorem pair_scaling (U : Matrix N N ℚ_[p]) (D : I → ℤ) (e : N → ℤ)
    (v : J → I → N → ℚ_[p]) (T : N → Finset I)
    (support : ∀ j i l, (U *ᵥ v j i) l ≠ 0 → i ∈ T l) :
    (Submodule.span ℤ_[p] (Set.range fun j => ∑ i, (p : ℚ_[p]) ^ D i • v j i)).map
      ((Matrix.toLin' (diagonal (fun l => (p : ℚ_[p]) ^ (-e l)) * U)).restrictScalars ℤ_[p]) =
      Submodule.span ℤ_[p] (Set.range fun j => ∑ t : I × N,
        (p : ℚ_[p]) ^ (if t.1 ∈ T t.2 then D t.1 - e t.2 else 0 : ℤ) •
          Pi.single t.2 ((U *ᵥ v j t.1) t.2)) := by
  rw [Submodule.map_span,← Set.range_comp]
  apply congrArg (Submodule.span ℤ_[p])
  apply congrArg Set.range
  funext j
  change Matrix.toLin' _ (∑ i, (p : ℚ_[p]) ^ D i • v j i) = _
  rw [map_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,Matrix.toLin'_apply,← mulVec_mulVec]
  funext l
  simp only [Pi.smul_apply,mulVec_diagonal,smul_eq_mul,Finset.sum_apply,Pi.single_apply,
    mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  by_cases h : (U *ᵥ v j i) l = 0
  · simp [h]
  rw [if_pos (support j i l h),← mul_assoc,← zpow_add₀
    (show (p : ℚ_[p]) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero),sub_eq_add_neg]

theorem pair_stability (U : Matrix N N ℚ_[p]) (phase : ℕ → S)
    (D : ℕ → I → ℤ) (e : ℕ → N → ℤ) (ρ : I → ℚ) (r : N → ℚ)
    (b : S → I → ℚ) (c : S → N → ℚ)
    (T : N → Finset I) (le : ∀ j, ∀ i ∈ T j, r j ≤ ρ i)
    (hd : ∀ᶠ n in atTop, ∀ i, (D n i : ℚ) = ρ i * 2^n + b (phase n) i)
    (he : ∀ᶠ n in atTop, ∀ j, (e n j : ℚ) = r j * 2^n + c (phase n) j)
    (L : ℕ → Submodule ℤ_[p] (N → ℚ_[p])) (v : S → J → I → N → ℚ_[p])
    (gen : ∀ᶠ n in atTop, L n = Submodule.span ℤ_[p] (Set.range fun j =>
      ∑ i, (p : ℚ_[p]) ^ D n i • v (phase n) j i))
    (support : ∀ s j i l, (U *ᵥ v s j i) l ≠ 0 → i ∈ T l)
    (W : Submodule ℤ_[p] (N → ℚ_[p])) (hw : (W : Set (N → ℚ_[p])) ∈ 𝓝 0)
    (inside : ∀ᶠ n in atTop, W ≤ (L n).map
      ((Matrix.toLin' (diagonal (fun k => (p : ℚ_[p]) ^ (-e n k)) * U)).restrictScalars ℤ_[p])) :
    ∃ F : S → Submodule ℤ_[p] (N → ℚ_[p]), ∀ᶠ n in atTop, (L n).map
      ((Matrix.toLin' (diagonal (fun k => (p : ℚ_[p]) ^ (-e n k)) * U)).restrictScalars ℤ_[p])
        = F (phase n) := by
  refine phaseSpanStable phase (fun s j (t : I × N) => Pi.single t.2 ((U *ᵥ v s j t.1) t.2))
    (fun n t => if t.1 ∈ T t.2 then D n t.1 - e n t.2 else 0)
    (fun t => if t.1 ∈ T t.2 then ρ t.1 - r t.2 else 0)
    (fun s t => if t.1 ∈ T t.2 then b s t.1 - c s t.2 else 0) ?_ ?_ _ ?_ W hw inside
  · intro t
    split
    · exact sub_nonneg.mpr (le _ _ ‹_›)
    · exact le_rfl
  · filter_upwards [hd,he] with n hn hm
    intro t
    by_cases h : t.1 ∈ T t.2
    · simp only [if_pos h,Int.cast_sub,hn,hm]; ring
    · simp [h]
  · filter_upwards [gen] with n hn
    rw [hn]
    exact pair_scaling U (D n) (e n) _ T (support _)
end Q473Plus.Exact
