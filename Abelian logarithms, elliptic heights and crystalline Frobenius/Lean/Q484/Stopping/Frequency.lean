import Mathlib

namespace Q484.Stopping

/- Lines 1225–1234. Work throughout with cleared denominators.
The coordinate tests are the integer divisibilities from equal restrictions. -/
private theorem frequency_small_quotient {N a d : ℤ} (hN : 0 < N)
    (ha : 0 < a) (hd : |d| < N) (ht : N ∣ a * d) :
    ∃ z : ℤ, a * d = N * z ∧ |z| < a := by
  obtain ⟨z, hz⟩ := ht
  refine ⟨z, hz, ?_⟩
  apply lt_of_mul_lt_mul_left _ hN.le
  calc
    N * |z| = |N * z| := by rw [abs_mul, abs_of_pos hN]
    _ = a * |d| := by rw [← hz, abs_mul, abs_of_pos ha]
    _ < a * N := mul_lt_mul_of_pos_left hd ha
    _ = N * a := mul_comm _ _

theorem frequency_coordinates {ι : Type*} [DecidableEq ι] (e : ι)
    {N q L : ℤ} (hN : 0 < N) (hq : 0 < q) (hL : 0 < L)
    (d : ι → ℤ) (hd : ∀ i, |d i| < N)
    (he : N ∣ q * L * d e) (ho : ∀ i, i ≠ e → N ∣ L * d i) :
    ∃ (j : ℤ) (f : ι → ℤ), |j| < q * L ∧ f e = 0 ∧
      (∀ i, |f i| < L) ∧
      ∀ i, q * L * d i = N * ((if i = e then j else 0) + q * f i) := by
  obtain ⟨j, hj, hb⟩ := frequency_small_quotient hN (mul_pos hq hL) (hd e) he
  have h : ∀ i, ∃ z : ℤ, |z| < L ∧ (i = e → z = 0) ∧
      (i ≠ e → L * d i = N * z) := by
    intro i
    by_cases hi : i = e
    · exact ⟨0, by simpa using hL, fun _ => rfl, fun hn => (hn hi).elim⟩
    obtain ⟨z, hz, hzb⟩ := frequency_small_quotient hN hL (hd i) (ho i hi)
    exact ⟨z, hzb, fun h' => (hi h').elim, fun _ => hz⟩
  choose f hf using h
  refine ⟨j, f, hb, (hf e).2.1 rfl, fun i => (hf i).1, ?_⟩
  intro i
  by_cases hi : i = e
  · subst i
    simp [hj, (hf e).2.1 rfl]
  rw [ite_eq_right hi, zero_add, mul_assoc, (hf i).2.2 hi]
  ring

/- For each prime ell the complementary lift c of a coordinate vector
satisfies e_i = w + c + ell • z. The scaled test vector q*(L/ell) • c
belongs to S₀. Apply this lemma with F the integral frequency form. -/
theorem frequency_complement_test {V : Type*} [AddCommGroup V]
    (F : V →ₗ[ℤ] ℤ) {x w c z : V} {l r q N : ℤ}
    (hN : N ≠ 0) (hr : r ≠ 0) (hc : IsCoprime l q)
    (hx : x = w + c + l • z) (hw : F w = 0)
    (D : V →ₗ[ℤ] ℤ) (hD : ∀ v, l * r * D v = N * F v)
    (ht : N ∣ D ((q * r) • c)) : l ∣ F x := by
  obtain ⟨a, ha⟩ := ht
  rw [map_zsmul, zsmul_eq_mul, Int.cast_id] at ha
  have he : q * F c = l * a := by
    apply mul_left_cancel₀ (mul_ne_zero hN hr)
    calc
      N * r * (q * F c) = q * r * (N * F c) := by ring
      _ = l * r * (q * r * D c) := by rw [← hD c]; ring
      _ = N * r * (l * a) := by rw [ha]; ring
  have hd : l ∣ F c := hc.dvd_of_dvd_mul_left ⟨a, he⟩
  rw [hx, map_add, map_add, hw, zero_add, map_zsmul, zsmul_eq_mul, Int.cast_id]
  exact dvd_add hd (dvd_mul_right _ _)

theorem frequency_integral_exclusion {ι : Type*} (s : Finset ℤ)
    (hc : Set.Pairwise (↑s : Set ℤ) (fun a b => IsCoprime a b))
    (F : ι → ℤ) (hb : ∀ i, |F i| < ∏ l ∈ s, l)
    (ht : ∀ i, ∀ l ∈ s, l ∣ F i) : F = 0 := by
  funext i
  have hd : (∏ l ∈ s, l) ∣ F i := Finset.prod_dvd_of_coprime hc (ht i)
  have hd' : (∏ l ∈ s, l) ∣ |F i| := by
    rcases le_total 0 (F i) with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; exact dvd_neg.mpr hd
  change F i = 0
  by_contra hn
  exact (not_le_of_gt (hb i)) (Int.le_of_dvd (abs_pos.mpr hn) hd')

end Q484.Stopping

namespace Q484.Stopping

theorem frequency_scaled_test {V : Type*} [AddCommGroup V]
    (s : Finset ℤ) (C : ℤ → Submodule ℤ V)
    (hC : ∀ l ∈ s, ∀ v, l • v ∈ C l)
    (E D : V →ₗ[ℤ] ℤ) {q N l : ℤ} {c : V} (hc : c ∈ C l)
    (ht : ∀ v, q ∣ E v → (∀ t ∈ s, v ∈ C t) → N ∣ D v) :
    N ∣ D ((q * ∏ t ∈ s.erase l, t) • c) := by
  apply ht
  · rw [map_zsmul, zsmul_eq_mul, Int.cast_id, mul_assoc]
    exact dvd_mul_right _ _
  intro t hts
  by_cases he : t = l
  · subst t
    exact (C l).smul_mem _ hc
  have hd : t ∣ ∏ u ∈ s.erase l, u :=
    Finset.dvd_prod_of_mem (fun u : ℤ => u) (Finset.mem_erase.mpr ⟨he, hts⟩)
  obtain ⟨a, ha⟩ := hd
  rw [ha, ← mul_assoc, mul_comm q t, mul_assoc, mul_smul]
  exact hC t hts _

end Q484.Stopping


