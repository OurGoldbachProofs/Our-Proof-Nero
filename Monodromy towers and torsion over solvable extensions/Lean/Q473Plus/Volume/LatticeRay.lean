import Mathlib

namespace Q473Plus.Volume

variable {G : Type*} [AddCommGroup G] (L : AddSubgroup G) (v : G)

/-- The coefficients of the lattice points on a ray are exactly the
multiples of the order of its direction in the quotient. -/
theorem ray_mem_iff_dvd (n : ℕ) :
    n • v ∈ L ↔ addOrderOf (v : G ⧸ L) ∣ n := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero]
  change n • v ∈ L ↔ n • (QuotientAddGroup.mk' L v) = 0
  rw [← map_nsmul]
  exact (QuotientAddGroup.eq_zero_iff (n • v)).symm

theorem ray_intersection :
    Set.range (fun n : ℕ => n • v) ∩ (L : Set G) =
      Set.range (fun k : ℕ => k • (addOrderOf (v : G ⧸ L) • v)) := by
  ext x
  constructor
  · rintro ⟨⟨n, rfl⟩, hn⟩
    obtain ⟨k, rfl⟩ := (ray_mem_iff_dvd L v n).mp hn
    refine ⟨k, ?_⟩
    change k • (addOrderOf (v : G ⧸ L) • v) = (addOrderOf (v : G ⧸ L) * k) • v
    rw [← mul_smul, Nat.mul_comm]
  · rintro ⟨k, rfl⟩
    change k • (addOrderOf (v : G ⧸ L) • v) ∈
      Set.range (fun n : ℕ => n • v) ∩ (L : Set G)
    rw [← mul_smul]
    exact ⟨⟨k * addOrderOf (v : G ⧸ L), rfl⟩,
      (ray_mem_iff_dvd L v _).mpr (dvd_mul_left _ _)⟩

/-- A finite-index lattice meets the ray first at this positive coefficient. -/
theorem ray_first_multiple [Finite (G ⧸ L)] :
    IsLeast {n : ℕ | 0 < n ∧ n • v ∈ L} (addOrderOf (v : G ⧸ L)) := by
  refine ⟨⟨addOrderOf_pos _, (ray_mem_iff_dvd L v _).mpr dvd_rfl⟩, ?_⟩
  intro n hn
  exact Nat.le_of_dvd hn.1 ((ray_mem_iff_dvd L v n).mp hn.2)

/-- Every sheet of the local connected cover has the same return time. -/
theorem ray_translation_period (sheet : G ⧸ L) :
    Function.minimalPeriod (Equiv.addLeft (v : G ⧸ L)) sheet =
      addOrderOf (v : G ⧸ L) := by
  change Function.minimalPeriod ((v : G ⧸ L) + ·) sheet =
    Function.minimalPeriod ((v : G ⧸ L) + ·) 0
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, add_left_iterate_apply,
    add_eq_right, add_zero]

theorem ray_translation_return (sheet : G ⧸ L) (n : ℕ) :
    Function.IsPeriodicPt (Equiv.addLeft (v : G ⧸ L)) n sheet ↔ n • v ∈ L := by
  rw [Function.isPeriodicPt_iff_minimalPeriod_dvd, ray_translation_period,
    ray_mem_iff_dvd]

end Q473Plus.Volume
