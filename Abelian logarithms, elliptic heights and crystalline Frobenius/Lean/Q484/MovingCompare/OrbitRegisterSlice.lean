import Q484.MovingCompare.GridPositive
import Q484.MovingCompare.FullScale
import Q484.Smooth.SliceDimension
import Q484.Main.Orbit

namespace Q484.MovingCompare
open Q484.Main Q484.Scales Q484.Smooth Filter

noncomputable def register_data_equiv (H m N s : ℕ) :
    Fin (Fintype.card (sliceData H m N s)) ≃ sliceData H m N s :=
  (Fintype.equivFin _).symm

theorem orbit_register_slice {H m N s : ℕ} (hH : 0 < H) (hN : 2^s ≤ N) :
    Nonempty (sliceData H m N s) ∧ 0 < Fintype.card (sliceData H m N s) ∧
      Nonempty (Fin (Fintype.card (sliceData H m N s)) ≃ sliceData H m N s) := by
  have h : 0 < N / 2^s := Nat.div_pos hN (by positivity)
  letI : Nonempty (sliceData H m N s) := ⟨(⟨0,hH⟩, fun _ => ⟨0,h⟩)⟩
  exact ⟨inferInstance, Fintype.card_pos, ⟨register_data_equiv H m N s⟩⟩

theorem eventual_orbit_register_slice {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ∀ᶠ i in atTop,
      let m := (Fintype.card (Fin 1 × Letter (Fin n)))^k * ⌈(X (seq i))^3⌉₊^k
      let s := gridS k (seq i)
      let N := (seq i)^k
      0 < m*s ∧ 2^s ≤ N ∧ ∀ H : ℕ, 0 < H →
        Nonempty (sliceData H m N s) ∧ 0 < Fintype.card (sliceData H m N s) ∧
        Nonempty (Fin (Fintype.card (sliceData H m N s)) ≃ sliceData H m N s) := by
  have hk' : 0 < k := by omega
  filter_upwards [grid_positive scale hk', full_scale scale k, scale.grid_dyadic hk',
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i hs hl hd hr
  intro m s N
  have hd' : 0 < Fintype.card (Fin 1 × Letter (Fin n)) := Fintype.card_pos
  change 1 ≤ smoothR (seq i) at hr
  have hN : 2^s ≤ N := by
    have h := (le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 2^gridS k (seq i))
      (one_le_pow₀ hr (n := 20))).trans hd.2
    unfold s N
    exact_mod_cast h
  exact ⟨Nat.mul_pos (Nat.mul_pos (pow_pos hd' k) hl.1) hs, hN,
    fun H hH => orbit_register_slice hH hN⟩

end Q484.MovingCompare
