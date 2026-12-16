import Q484.Rank.PowerLog
import Q484.Geometry.Multiples

namespace Q484.Rank
open Q484.Geometry Filter Topology
open scoped CategoryTheory.MonObj

theorem simultaneous_multiple {G I : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [Fintype I]
    (W : AddSubgroup G) (hW : IsOpen (W : Set G)) (x : I → G) :
    ∃ n : ℕ, 0 < n ∧ ∀ j, n • x j ∈ W := by
  classical
  choose a ha hm using fun j => compact_positive_multiple W hW (x j)
  refine ⟨∏ j, a j, Finset.prod_pos (fun j _ => ha j), fun j => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ j)
  rw [hk, Nat.mul_comm, mul_smul]
  exact W.nsmul_mem (hm j) k

theorem local_power_log_coords (p : ℕ) [Fact p.Prime]
    {K E : Type} [Field K] [CharZero K] [NontriviallyNormedField E] [CharZero E]
    [NormedAlgebra ℚ_[p] E] [Algebra K E]
    (A : AbelianVariety ℚ) (B : AbelianVariety K)
    {ι₁ ρ : Type} [Fintype ι₁] [Fintype ρ]
    [TopologicalSpace (A.pointsOver ℚ_[p])] [IsTopologicalAddGroup (A.pointsOver ℚ_[p])]
    [CompactSpace (A.pointsOver ℚ_[p])] (D : A.parameters ρ)
    (log : A.pointsOver ℚ_[p] →+ (ρ → ℚ_[p]))
    (hnorm : ∀ x : A.points, ParameterLimit (K := ℚ_[p]) p (A.parameterValues D) x
      (log (A.extend ℚ_[p] x)))
    (equiv : B.points ≃+ (ι₁ → A.pointsOver K))
    {g : ℕ} (C : B.parameters (Fin g)) (f : B.points →+ (Fin g → E))
    (hn : B.normalizedLog p C f) (sel : ι₁ × ρ ≃ Fin g)
    (W : AddSubgroup (A.pointsOver ℚ_[p])) (hW : IsOpen (W : Set (A.pointsOver ℚ_[p])))
    (hmatch : ∀ v : ι₁ → A.points, (∀ j, A.extend ℚ_[p] (v j) ∈ W) →
      ∀ i : ι₁ × ρ, B.parameterValues (L := E) C
        (equiv.symm (fun j => A.extend K (v j))) (sel i) =
        algebraMap ℚ_[p] E (A.parameterValues (L := ℚ_[p]) D (v i.1) i.2)) :
    ∀ (v : ι₁ → A.points) (i : ι₁ × ρ),
      f (equiv.symm (fun j => A.extend K (v j))) (sel i) =
        algebraMap ℚ_[p] E (log (A.extend ℚ_[p] (v i.1)) i.2) := by
  apply power_log_coords p A B D log hnorm equiv C f hn sel
  intro v
  obtain ⟨n, hn', hv⟩ := simultaneous_multiple W hW (fun j => A.extend ℚ_[p] (v j))
  refine ⟨n, hn', fun m _ => Eventually.of_forall fun k => ?_⟩
  apply hmatch (fun j => (p^k) • ((m*n) • v j))
  intro j
  rw [map_nsmul, map_nsmul, mul_smul]
  exact W.nsmul_mem (W.nsmul_mem (hv j) m) (p^k)

end Q484.Rank
