import Mathlib

namespace Q484.Geometry
open Filter Topology
variable {P K V : Type*} [AddCommGroup P] [NontriviallyNormedField K]
  [CharZero K] [NormedAddCommGroup V] [NormedSpace K V]

/-- Normalization using a regular parameter vector along a contracting
orbit. The parameter vector may be extended arbitrarily off its domain. -/
def ParameterLimit (p : ℕ) (t : P → V) (x : P) (v : V) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, 0 < m →
    Tendsto (fun k : ℕ => ((p : K)^k)⁻¹ • t ((p^k) • ((m*n) • x)))
      atTop (𝓝 ((m*n) • v))

theorem parameterLimit_unique (p : ℕ) (t : P → V) (x : P) {v w : V}
    (hv : ParameterLimit (K := K) p t x v)
    (hw : ParameterLimit (K := K) p t x w) : v = w := by
  obtain ⟨n, hn, h⟩ := hv
  obtain ⟨m, hm, h'⟩ := hw
  have he := h' n hn
  rw [Nat.mul_comm n m] at he
  have hz : (m*n) • (v - w) = 0 := by
    rw [smul_sub, tendsto_nhds_unique (h m hm) he, sub_self]
  rw [← Nat.cast_smul_eq_nsmul K] at hz
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left
    (Nat.cast_ne_zero.mpr (Nat.mul_pos hm hn).ne'))

/-- A differentiable one-parameter curve in regular coordinates gives
the logarithm normalization by taking difference quotients. -/
theorem parameterLimit_of_curve (p : ℕ) (hp : 0 < p) (hc : ‖(p : K)‖ < 1)
    (t : P → V) (x : P) (v : V) (n : ℕ) (hn : 0 < n)
    (curves : ∀ m : ℕ, 0 < m → ∃ F : K → V, F 0 = 0 ∧
      HasDerivAt F ((m*n) • v) 0 ∧
      ∀ᶠ k : ℕ in atTop, F ((p : K)^k) = t ((p^k) • ((m*n) • x))) :
    ParameterLimit (K := K) p t x v := by
  refine ⟨n, hn, ?_⟩
  intro m hm
  obtain ⟨F, h0, hf, hmatch⟩ := curves m hm
  have ht : Tendsto (fun k : ℕ => (p : K)^k) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc,
      Eventually.of_forall fun k => pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne')⟩
  refine (hf.tendsto_slope.comp ht).congr' ?_
  filter_upwards [hmatch] with k hk
  simp only [Function.comp_apply, slope_def_module, h0, sub_zero, hk]

end Q484.Geometry

