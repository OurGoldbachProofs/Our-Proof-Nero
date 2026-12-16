import Q484.Geometry.Limit

namespace Q484.Geometry
open Filter Topology

variable {G K V : Type*} [AddCommGroup G] [NontriviallyNormedField K]
  [CharZero K] [NormedAddCommGroup V] [NormedSpace K V]

theorem parameterLimit_on_curve (p : ℕ) (hp : 0 < p) (hc : ‖(p : K)‖ < 1)
    (integral : ∀ n : ℕ, ‖(n : K)‖ ≤ 1)
    (t : G → V)
    (c : K → G) (v : V) (h0 : t (c 0) = 0) (hd : HasDerivAt (t ∘ c) v 0)
    (r : ℝ) (hr : 0 < r)
    (ha : ∀ x y : K, ‖x‖ < r → ‖y‖ < r → c (x+y) = c x + c y)
    (z : K) (hz : ‖z‖ < r) : ParameterLimit (K := K) p t (c z) (z • v) := by
  have hm (m : ℕ) : ‖(m : K) * z‖ < r := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (integral m)) hz
  have hzero : c 0 = 0 := by
    have h := ha 0 0 (by simpa using hr) (by simpa using hr)
    rw [zero_add] at h
    exact add_left_cancel ((add_zero (c 0)).trans h).symm
  have hmul (m : ℕ) : c ((m : K) * z) = m • c z := by
    induction m with
    | zero => simp [hzero]
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ha _ _ (hm m) hz, ih, succ_nsmul]

  apply parameterLimit_of_curve p hp hc t _ _ 1 (by decide)
  intro m _
  rw [mul_one]
  let a := (m : K) * z
  refine ⟨(t ∘ c) ∘ (fun u : K => u * a), by simpa using h0, ?_, ?_⟩
  · have hf : HasDerivAt (fun u : K => u * a) a 0 := by
      simpa using (hasDerivAt_id' (0 : K)).mul_const a
    have hg : HasDerivAt (t ∘ c) v ((0 : K) * a) := by simpa using hd
    rw [← Nat.cast_smul_eq_nsmul K, ← mul_smul]
    exact hg.scomp (0 : K) hf
  · apply Eventually.of_forall
    intro k
    change t (c ((p : K)^k * ((m : K) * z))) = _
    rw [← mul_assoc, ← Nat.cast_pow, ← Nat.cast_mul, hmul, mul_smul]

theorem logarithm_on_curve (p : ℕ) (hp : 0 < p) (hc : ‖(p : K)‖ < 1)
    (integral : ∀ n : ℕ, ‖(n : K)‖ ≤ 1)
    (t : G → V) (log : G →+ V) (hnorm : ∀ x, ParameterLimit (K := K) p t x (log x))
    (c : K → G) (v : V) (h0 : t (c 0) = 0) (hd : HasDerivAt (t ∘ c) v 0)
    (r : ℝ) (hr : 0 < r)
    (ha : ∀ x y : K, ‖x‖ < r → ‖y‖ < r → c (x+y) = c x + c y)
    (z : K) (hz : ‖z‖ < r) : log (c z) = z • v := by
  exact parameterLimit_unique p t (c z) (hnorm _)
    (parameterLimit_on_curve p hp hc integral t c v h0 hd r hr ha z hz)

theorem logarithm_on_ambient_curve {P : Type*} [AddCommGroup P]
    (p : ℕ) (hp : 0 < p) (hc : ‖(p : K)‖ < 1)
    (integral : ∀ n : ℕ, ‖(n : K)‖ ≤ 1)
    (i : P →+ G) (t : G → V) (log : P →+ V)
    (hnorm : ∀ x, ParameterLimit (K := K) p (t ∘ i) x (log x))
    (c : K → G) (v : V) (h0 : t (c 0) = 0) (hd : HasDerivAt (t ∘ c) v 0)
    (r : ℝ) (hr : 0 < r)
    (ha : ∀ x y : K, ‖x‖ < r → ‖y‖ < r → c (x+y) = c x + c y)
    (z : K) (hz : ‖z‖ < r) (x : P) (hx : i x = c z) : log x = z • v := by
  refine parameterLimit_unique p (t ∘ i) x (hnorm x) ?_
  obtain ⟨n,hn,h⟩ := parameterLimit_on_curve p hp hc integral t c v h0 hd r hr ha z hz
  refine ⟨n,hn,fun m hm => ?_⟩
  simpa only [Function.comp_apply, map_nsmul, hx] using h m hm

end Q484.Geometry

