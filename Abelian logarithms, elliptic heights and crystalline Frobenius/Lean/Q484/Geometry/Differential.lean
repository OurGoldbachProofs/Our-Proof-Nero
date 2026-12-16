import Mathlib

namespace Q484.Geometry

open Filter Topology

variable {K V W : Type*} [NontriviallyNormedField K] [CharZero K]
  [NormedAddCommGroup V] [NormedSpace K V]
  [NormedAddCommGroup W] [NormedSpace K W]

/-- In local exponential coordinates a homomorphism agrees with its
differential. Only compatibility on the contracting integer multiples
of the given point is needed. -/
theorem differential_on_multiples (p : ℕ) (hp : 0 < p) (hc : ‖(p : K)‖ < 1)
    (F : V → W) (T : V →L[K] W) (hf : HasFDerivAt F T 0)
    (hz : F 0 = 0) (v : V) (hm : ∀ n : ℕ, F ((p ^ n) • v) = (p ^ n) • F v) :
    F v = T v := by
  by_cases hv : v = 0
  · rw [hv, hz, map_zero]
  by_contra hne
  have ha : 0 < ‖F v - T v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hb : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h := hf.isLittleO.def (show 0 < ‖F v - T v‖ / 2 / ‖v‖ by positivity)
  have ht : Tendsto (fun n : ℕ => ((p : K)^n) • v) atTop (𝓝 (0 : V)) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc).smul
      (tendsto_const_nhds (x := v))
  obtain ⟨n, hn⟩ := (ht.eventually h).exists
  have he : F (((p : K)^n) • v) = ((p : K)^n) • F v := by
    simpa only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] using hm n
  simp only [hz, sub_zero, he, map_smul, ← smul_sub, norm_smul] at hn
  rw [← mul_assoc, mul_comm (‖F v - T v‖ / 2 / ‖v‖), mul_assoc,
    div_mul_cancel₀ _ hb.ne'] at hn
  have hpos : 0 < ‖(p : K)^n‖ :=
    norm_pos_iff.mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne'))
  have := (mul_le_mul_iff_right₀ hpos).mp hn
  linarith

/-- The homomorphism in logarithmic charts has derivative T at zero.
This suffices to identify its action on all logarithms. -/
theorem logarithm_differential {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (p : ℕ) (hp : 0 < p) (hc : ‖(p : K)‖ < 1)
    (L : G →+ V) (M : H →+ W) (f : G →+ H)
    (U : AddSubgroup G) (cover : ∀ x : G, ∃ n : ℕ, 0 < n ∧ n • x ∈ U)
    (F : V → W) (T : V →L[K] W) (hf : HasFDerivAt F T 0)
    (chart : ∀ y ∈ U, F (L y) = M (f y)) (x : G) :
    M (f x) = T (L x) := by
  have h0 : F 0 = 0 := by simpa using chart 0 U.zero_mem
  obtain ⟨n, hn, hu⟩ := cover x
  have he : F (L (n • x)) = T (L (n • x)) := by
    refine differential_on_multiples p hp hc F T hf h0 _ ?_
    intro m
    rw [← map_nsmul, chart _ (U.nsmul_mem hu _), chart _ hu, map_nsmul, map_nsmul]
  rw [chart _ hu, map_nsmul, map_nsmul, map_nsmul, map_nsmul] at he
  have hz : n • (M (f x) - T (L x)) = 0 := by
    rw [smul_sub, he, sub_self]
  rw [← Nat.cast_smul_eq_nsmul K] at hz
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left
    (Nat.cast_ne_zero.mpr hn.ne'))

end Q484.Geometry

