import Mathlib

namespace Q484.Crystal
open IsLocalRing

variable {A K : Type*} [CommRing A] [Field K] (i : A →+* K)

private theorem trace_slope_div_mem (a b : A) (hb : IsUnit b) :
    i a / i b ∈ i.range := by
  refine ⟨a * (↑(hb.unit⁻¹) : A),?_⟩
  apply (eq_div_iff (hb.map i).ne_zero).mpr
  rw [← map_mul,mul_assoc,show (↑(hb.unit⁻¹) : A)*b = 1 from hb.unit.inv_val,mul_one]

variable [IsLocalRing A]

theorem trace_slope_integral_of_terms (N : ℕ) (hN : IsUnit (N : A))
    (x y : A) (X Y : ℕ → A)
    (sep : ∀ n ∈ Finset.range N, residue A (X n) ≠ residue A x)
    (s : ℕ → K) (hs : ∀ n ∈ Finset.range N, s n = (i (Y n)-i y)/(i (X n)-i x))
    (d : K) (eq : (N : K)*d = ∑ n ∈ Finset.range N, s n) :
    ∃ a : A, i a = d := by
  have mem : (∑ n ∈ Finset.range N, s n) ∈ i.range := by
    apply i.range.sum_mem
    intro n hn
    have unit : IsUnit (X n - x) := (residue_ne_zero_iff_isUnit _).mp (by
      rw [map_sub]
      exact sub_ne_zero.mpr (sep n hn))
    rw [hs n hn,← map_sub,← map_sub]
    exact trace_slope_div_mem i (Y n-y) (X n-x) unit
  obtain ⟨a,ha⟩ := RingHom.mem_range.mp mem
  have e : d = i a / i (N : A) := by
    apply (eq_div_iff (hN.map i).ne_zero).mpr
    rw [map_natCast,mul_comm,eq,ha]
  rw [e]
  exact RingHom.mem_range.mp (trace_slope_div_mem i a (N : A) hN)

theorem trace_slope_integral (N : ℕ) (hN : IsUnit (N : A))
    (x y : A) (X Y : ℕ → A)
    (sep : ∀ n ∈ Finset.range N, residue A (X n) ≠ residue A x)
    (d : K) (eq : (N : K)*d = ∑ n ∈ Finset.range N, (i (Y n)-i y)/(i (X n)-i x)) :
    ∃ a : A, i a = d :=
  trace_slope_integral_of_terms i N hN x y X Y sep
    (fun n => (i (Y n)-i y)/(i (X n)-i x)) (fun _ _ => rfl) d eq

end Q484.Crystal
