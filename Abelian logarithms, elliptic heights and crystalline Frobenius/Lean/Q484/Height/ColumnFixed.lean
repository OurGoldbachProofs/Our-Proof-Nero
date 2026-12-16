import Q484.Height.ColumnReduction

namespace Q484.Height

variable {Y Z G Γ : Type} [AddCommGroup Y] [AddCommGroup Z]
  {p N : ℕ}

theorem column_fixed [Group G] [Group Γ] [DistribMulAction G Y] [DistribMulAction Γ Z]
    (h : p ∣ N) (j : Y →+ Z) (inj : Function.Injective j)
    (restrict : Γ → G) (comm : ∀ γ y, j (restrict γ • y) = γ • j y)
    (fixed : ∀ (γ : Γ) (z : Z), p • z = 0 → γ • z = z)
    (γ : Γ) (z : killedBy N Y) :
    (N/p) • (restrict γ • z.val) = (N/p) • z.val := by
  apply inj
  rw [map_nsmul, map_nsmul, comm, smul_comm (N/p) γ]
  exact fixed γ _ (columnTorsion h j z).property

/-- Divisibility is needed only for the quotient N/p. -/
theorem columnTorsion_surjective (h : p ∣ N) (j : Y →+ Z)
    (onto : Function.Surjective (torsionProjection N j))
    (divide : Function.Surjective (fun w : Z => (N/p) • w)) :
    Function.Surjective (columnTorsion h j) := by
  intro z
  obtain ⟨w,hw⟩ := divide z.val
  change (N/p) • w = z.val at hw
  have hn : N • w = 0 := by
    calc
      N • w = (p * (N/p)) • w := congrArg (fun n : ℕ => n • w) (Nat.mul_div_cancel' h).symm
      _ = 0 := by rw [mul_smul,hw]; exact z.property
  obtain ⟨y,hy⟩ := onto ⟨w,hn⟩
  have hj : j y.val = w := congrArg Subtype.val hy
  exact ⟨y, Subtype.ext ((congrArg (fun t : Z => (N/p) • t) hj).trans hw)⟩

end Q484.Height