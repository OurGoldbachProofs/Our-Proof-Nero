import Mathlib

namespace Q484.Height

/-- A finite-index chart detects all p-primary torsion at a single
finite quotient. In particular, the comparison with the completed group
does not need a separate injectivity assumption on the torsion. -/
theorem torsion_detected_at_level {p : ℕ} [Fact p.Prime]
    {X : Type*} [AddCommGroup X] (H : AddSubgroup X)
    (finite : H.index ≠ 0) (log : X →+ ℚ_[p]) (chart : Set.InjOn log H) :
    ∃ a : ℕ, ∀ (x : X) (b : ℕ), p ^ b • x = 0 → (∃ y : X, p ^ a • y = x) → x = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨a,m,hm,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd finite p hp.ne_one
  refine ⟨a, ?_⟩
  rintro x b hx ⟨y,rfl⟩
  have hy : log y = 0 := by
    have h := congrArg log hx
    rw [map_nsmul, map_nsmul, map_zero, nsmul_eq_mul, nsmul_eq_mul] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
      (Nat.cast_ne_zero.mpr (pow_ne_zero b hp.ne_zero)))).resolve_left
        (Nat.cast_ne_zero.mpr (pow_ne_zero a hp.ne_zero))
  have hmy : m • (p ^ a • y) = 0 := by
    rw [← mul_smul, mul_comm, ← he]
    exact chart (H.nsmul_index_mem y) H.zero_mem (by rw [map_nsmul, hy, smul_zero, map_zero])
  have cop : Nat.Coprime (p^b) m := (hp.coprime_iff_not_dvd.mpr hm).pow_left _
  have hd : addOrderOf (p^a • y) ∣ 1 :=
    (Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx)
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hmy)).trans (dvd_of_eq cop.gcd_eq_one)
  simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp hd

theorem completed_torsion_injective {p : ℕ} [Fact p.Prime]
    {X T Y : Type*} [AddCommGroup X] [AddCommGroup T] [AddCommGroup Y]
    (H : AddSubgroup X) (finite : H.index ≠ 0)
    (log : X →+ ℚ_[p]) (chart : Set.InjOn log H)
    (j : T →+ X) (hj : Function.Injective j) (primary : ∀ t : T, ∃ b : ℕ, p ^ b • t = 0)
    (ι : X →+ Y) (level : ∀ x, ι x = 0 → ∀ a : ℕ, ∃ y : X, p ^ a • y = x) :
    Function.Injective (fun t => ι (j t)) := by
  obtain ⟨a,ha⟩ := torsion_detected_at_level H finite log chart
  intro t s he
  obtain ⟨b,hb⟩ := primary (t-s)
  apply hj
  rw [← sub_eq_zero, ← map_sub]
  exact ha _ b (by rw [← map_nsmul, hb, map_zero])
    (level _ (by rw [map_sub, map_sub, sub_eq_zero]; exact he) a)

end Q484.Height
