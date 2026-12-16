import Q473Plus.Exact.PhaseColumns
import Q473Plus.Exact.SmithSpectrum

noncomputable section
namespace Q473Plus.Exact
open Matrix

variable {p m : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem columnFactor {A D : Matrix ι ι ℚ_[p]} (h : columnLattice D ≤ columnLattice A) :
    ∃ B : Matrix ι ι ℚ_[p], (∀ i j, ‖B i j‖ ≤ 1) ∧ D = A * B := by
  classical
  have col (j : ι) : ∃ c : ι → ℤ_[p],
      ∑ k, c k • (fun i => A i k) = (fun i => D i j) := by
    apply (Submodule.mem_span_range_iff_exists_fun ℤ_[p]).mp
    exact h (Submodule.subset_span ⟨j,rfl⟩)
  choose c hc using col
  refine ⟨Matrix.of (fun k j => (c j k : ℚ_[p])), fun i j => (c j i).property, ?_⟩
  ext i j
  have he := congrFun (hc j) i
  rw [Finset.sum_apply] at he
  rw [← he, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm (c j k : ℚ_[p]) (A i k)

theorem columnSmithPresentation (D A U : Matrix (Fin m) (Fin m) ℚ_[p])
    (hu : U * A = 1) (ha : ∀ i j, ‖A i j‖ ≤ 1) (hn : ∀ i j, ‖U i j‖ ≤ 1)
    (e : Fin m → ℤ) (he : Monotone e)
    (hs : columnLattice D = columnLattice
      (A * diagonal (fun i => (p : ℚ_[p]) ^ e i))) :
    smithPresentation D e := by
  let L := A * diagonal (fun i => (p : ℚ_[p]) ^ e i)
  let W := diagonal (fun i => (p : ℚ_[p]) ^ (-e i)) * U
  have hw : W * L = 1 := by
    unfold W L
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, hu, Matrix.one_mul, diagonal_mul_diagonal]
    have h : (fun i => (p : ℚ_[p]) ^ (-e i) * (p : ℚ_[p]) ^ e i) =
        (fun _ : Fin m => (1 : ℚ_[p])) := by
      funext i
      rw [← zpow_add₀ (show (p : ℚ_[p]) ≠ 0 by
        exact_mod_cast (Fact.out : Nat.Prime p).ne_zero),neg_add_cancel,zpow_zero]
    rw [h, diagonal_one]
  obtain ⟨B,hb,hd⟩ := columnFactor hs.le
  obtain ⟨V,hv,hl⟩ := columnFactor hs.ge
  have eq : L = L * B * V := hl.trans (congrArg (fun M => M * V) hd)
  have h := congrArg (fun M => W * M) eq
  change W * L = W * (L * B * V) at h
  rw [hw, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hw, Matrix.one_mul] at h
  exact ⟨he,A,B,U,V,hu,h.symm,ha,hb,hn,hv,hd⟩

end Q473Plus.Exact
