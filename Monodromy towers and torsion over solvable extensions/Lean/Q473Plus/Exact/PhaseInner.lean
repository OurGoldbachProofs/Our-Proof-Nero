import Q473Plus.Exact.ActiveInner
open Matrix Filter Topology
namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {N I J S : Type} [Fintype N] [DecidableEq N]
    [Fintype I] [Fintype J] [DecidableEq I]

theorem phase_inner (U : Matrix N N ℚ_[p]) (D : ℕ → I → ℤ)
    (T : N → Finset I) (ht : ∀ j, (T j).Nonempty)
    (L : ℕ → Submodule ℤ_[p] (N → ℚ_[p])) (c : ℕ)
    (u : ℕ → S) (v : S → J → I → N → ℚ_[p])
    (gen : ∀ᶠ n in atTop, L n = Submodule.span ℤ_[p] (Set.range fun j =>
      ∑ i, (p : ℚ_[p]) ^ D n i • v (u n) j i))
    (blocks : ∀ s j, ∀ i ∈ T j, ∃ a : J → ℤ_[p], ∀ l,
      ∑ k, a k • (U *ᵥ v s k l) = if l = i then Pi.single j ((p : ℚ_[p]) ^ c) else 0) :
    ∃ W : Submodule ℤ_[p] (N → ℚ_[p]), (W : Set (N → ℚ_[p])) ∈ 𝓝 0 ∧
      ∀ᶠ n in atTop, W ≤ (L n).map
        ((Matrix.toLin' (diagonal (fun j => (p : ℚ_[p]) ^ (-((T j).inf' (ht j) (D n)))) * U)).restrictScalars
          ℤ_[p]) := by
  apply active_inner U D T ht L c
  filter_upwards [gen] with n h
  intro j i hi
  obtain ⟨a,ha⟩ := blocks (u n) j i hi
  let w := fun k => ∑ l, (p : ℚ_[p]) ^ D n l • v (u n) k l
  refine ⟨∑ k, a k • w k,?_,?_⟩
  · rw [h]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,rfl⟩)
  · have eq : U *ᵥ (∑ k, a k • w k) = ∑ l, (p : ℚ_[p]) ^ D n l •
        ∑ k, a k • (U *ᵥ v (u n) k l) := by
      simp only [w,mulVec_sum,mulVec_smul,Finset.smul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => smul_comm _ _ _
    rw [eq]
    simp only [ha,smul_ite,smul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    funext l
    simp [Pi.single_apply,mul_ite]
end Q473Plus.Exact
