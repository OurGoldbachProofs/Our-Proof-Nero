import Q484.Geometry.ExpLimit
import Q484.Rank.LogChart
import Q484.Geometry.Statement

namespace Q484.Rank
open Q484.Geometry Filter
open scoped CategoryTheory.MonObj

theorem rational_parameter_limit (p : ℕ) [hp : Fact p.Prime]
    (A : AbelianVariety ℚ) {ρ : Type} [Fintype ρ]
    [TopologicalSpace (A.pointsOver ℚ_[p])] [IsTopologicalAddGroup (A.pointsOver ℚ_[p])]
    [CompactSpace (A.pointsOver ℚ_[p])]
    (D : A.parameters ρ) (log : A.pointsOver ℚ_[p] →+ (ρ → ℚ_[p]))
    (V : AddSubgroup (A.pointsOver ℚ_[p])) (hv : IsOpen (V : Set (A.pointsOver ℚ_[p])))
    (exp : (ρ → ℚ_[p]) → A.pointsOver ℚ_[p]) (hinv : ∀ y ∈ V, exp (log y) = y)
    (t : A.pointsOver ℚ_[p] → (ρ → ℚ_[p]))
    (ht : ∀ x : A.points, A.extend ℚ_[p] x ∈ V →
      t (A.extend ℚ_[p] x) = A.parameterValues (L := ℚ_[p]) D x)
    (hd : HasFDerivAt (t ∘ exp) (ContinuousLinearMap.id ℚ_[p] (ρ → ℚ_[p])) 0)
    (hz : t (exp 0) = 0) (x : A.points) :
    ParameterLimit (K := ℚ_[p]) p (A.parameterValues D) x (log (A.extend ℚ_[p] x)) := by
  obtain ⟨a, ha, hV⟩ := compact_positive_multiple V hv (A.extend ℚ_[p] x)
  obtain ⟨n, hn, h⟩ := parameterLimit_of_exp p hp.out.pos Padic.norm_p_lt_one V exp log t
    hinv hd hz (A.extend ℚ_[p] x) ⟨a, ha, hV⟩
  refine ⟨a*n, Nat.mul_pos ha hn, fun m hm => ?_⟩
  have hh := h (m*a) (Nat.mul_pos hm ha)
  rw [Nat.mul_assoc] at hh
  refine hh.congr' (Eventually.of_forall fun k => ?_)
  have hmV : (p^k) • ((m*(a*n)) • A.extend ℚ_[p] x) ∈ V := by
    rw [Nat.mul_comm a n, ← Nat.mul_assoc, mul_smul]
    exact V.nsmul_mem (V.nsmul_mem hV (m*n)) (p^k)
  have he := ht ((p^k) • ((m*(a*n)) • x)) (by simpa only [map_nsmul] using hmV)
  simp only [map_nsmul] at he
  rw [he]

end Q484.Rank
