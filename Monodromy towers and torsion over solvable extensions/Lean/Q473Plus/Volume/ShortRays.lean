import Mathlib

namespace Q473Plus.Volume

/-- Reduction modulo three preserves orders on finite rays by the
torsion-freeness of its principal congruence kernel. -/
theorem finite_ray_order {G H : Type*} [Group G] [Group H]
    (reduction : G →* H)
    (torsionFree : ∀ g : G, reduction g = 1 → IsOfFinOrder g → g = 1)
    (T : G) (hT : IsOfFinOrder T) : orderOf (reduction T) = orderOf T := by
  refine Nat.dvd_antisymm (orderOf_map_dvd reduction T) ?_
  apply orderOf_dvd_of_pow_eq_one
  apply torsionFree _ _ hT.pow
  rw [map_pow, pow_orderOf_eq_one]

/-- The set of short primitive rays is contained in a finite coordinate
box. The bound is independent of the covering level. -/
theorem short_rays_finite {ι : Type*} [Fintype ι] {ε : ℝ} (hε : 0 < ε) :
    {v : ι → ℕ | ε * (↑(∑ i, v i) : ℝ) < 1}.Finite := by
  classical
  obtain ⟨b, hb⟩ := exists_nat_gt (1 / ε)
  refine (Set.finite_range (fun u : ι → Fin b => fun i => (u i).val)).subset ?_
  intro v hv
  have hsum : (∑ i, v i) < b := by
    have h : (↑(∑ i, v i) : ℝ) < 1 / ε :=
      (lt_div_iff₀ hε).mpr (by rw [mul_comm]; exact hv)
    exact_mod_cast h.trans hb
  have bound (i : ι) : v i < b :=
    lt_of_le_of_lt (Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) hsum
  exact ⟨fun i => ⟨v i, bound i⟩, rfl⟩

end Q473Plus.Volume
