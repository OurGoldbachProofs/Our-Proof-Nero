import Q473Plus.Exact.UniformInner
import Q473Plus.Exact.ColumnBasisGenerators
open Matrix Filter Topology
namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {N I : Type} [Fintype N] [DecidableEq N]

theorem active_inner (U : Matrix N N ℚ_[p]) (D : ℕ → I → ℤ)
    (T : N → Finset I) (ht : ∀ j, (T j).Nonempty)
    (L : ℕ → Submodule ℤ_[p] (N → ℚ_[p])) (c : ℕ)
    (blocks : ∀ᶠ n in atTop, ∀ j, ∀ i ∈ T j, ∃ x ∈ L n,
      U *ᵥ x = Pi.single j ((p : ℚ_[p]) ^ D n i * (p : ℚ_[p]) ^ c)) :
    ∃ W : Submodule ℤ_[p] (N → ℚ_[p]), (W : Set (N → ℚ_[p])) ∈ 𝓝 0 ∧
      ∀ᶠ n in atTop, W ≤ (L n).map
        ((Matrix.toLin' (diagonal (fun j => (p : ℚ_[p]) ^ (-((T j).inf' (ht j) (D n)))) * U)).restrictScalars
          ℤ_[p]) := by
  let A : Matrix N N ℤ_[p] := diagonal (fun _ => (p : ℤ_[p]) ^ c)
  have hp : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hq : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  apply uniform_inner (fun _ _ : Unit => A) (fun _ => continuous_const)
    (fun _ => by simp [A,det_diagonal,hp])
  filter_upwards [blocks] with n h
  refine ⟨(),fun _ z => ?_⟩
  let e := fun j => (T j).inf' (ht j) (D n)
  have eq : integralInclusion (A *ᵥ z) = ∑ j : N, z j •
      Pi.single j ((p : ℚ_[p]) ^ c) := by
    funext k
    simp [A,integralInclusion,Finset.sum_apply,Pi.single_apply,Algebra.smul_def,mul_comm]
  rw [eq]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' (ht j) (D n)
  obtain ⟨x,hx,ex⟩ := h j i hi
  refine ⟨x,hx,?_⟩
  change (diagonal (fun l => (p : ℚ_[p]) ^ (-e l)) * U) *ᵥ x = _
  rw [← mulVec_mulVec,ex]
  funext k
  rw [mulVec_diagonal]
  by_cases hj : k = j
  · subst k
    simp only [Pi.single_eq_same,e,he,← mul_assoc,← zpow_add₀ hq,neg_add_cancel,zpow_zero,one_mul]
  · simp [Pi.single_apply,hj]
end Q473Plus.Exact
