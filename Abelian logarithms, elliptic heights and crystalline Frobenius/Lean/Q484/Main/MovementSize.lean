import Q484.Main.StageLattice
import Q484.Scales.Height

namespace Q484.Main
open Q484.Scales Q484.Stopping Q484.Readout

theorem movement_size {b r j d M u v : ℕ} (hb : 0 < b)
    (hr : d.factorial*d+d+1 ≤ r) (hM : d*d*M ≤ r) (hu : u+v=d) :
    let R := 2^prevBits b r j
    d * (R * (d * (M * (u.factorial * R ^ u * v)))) ≤ 2 ^ (3 * count b r j) := by
  intro R
  have hr1 : 1 ≤ r := by omega
  have ht : r ≤ count b r j := by
    simpa [count] using Nat.pow_le_pow_right hr1 (show 1 ≤ step b j from step_pos hb j)
  have hR : R ≤ 2^count b r j := Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)
  have hD : d*d*M ≤ 2^count b r j :=
    (hM.trans ht).trans (Nat.lt_two_pow_self (n := count b r j)).le
  calc
    _ = d*d*M * R * (u.factorial * R ^ u * v) := by ring
    _ ≤ 2^count b r j * 2^count b r j * 2^count b r j :=
      Nat.mul_le_mul (Nat.mul_le_mul hD hR) (height_bound hb hr hu)
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem movement_rows (k : ℕ) (τ : ℂ) (U : Matrix ι ι ℂ) (v : ι → ℂ)
    {b r : ℕ} (d j : ℕ) (hb : 0 < b) (hr : 1 ≤ r) :
    ∀ f ∈ stageSystem k τ U v d (level b d) (cutoff b) r j, ∀ i,
      (f i).natAbs ≤ 2^prevBits b r j := by
  intro f hf i
  rcases hf with hs | ⟨l,hl,hf,_⟩
  · exact (symmetric_form_bound hs i).trans (one_le_pow₀ (by decide))
  · have hh : ((f i).natAbs : ℤ) ≤ ((2^prevBits b r j : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      exact (hf i).trans (previous_cutoff hb hr hl)
    exact_mod_cast hh

end Q484.Main

