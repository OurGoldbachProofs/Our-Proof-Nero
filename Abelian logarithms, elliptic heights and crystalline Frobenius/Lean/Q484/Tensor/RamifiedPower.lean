import Mathlib

namespace Q484.Tensor

variable {S : Type*} [CommRing S]

theorem ramifiedPowerMap (p : Ideal ℤ) (w : Ideal S) :
    p.map (algebraMap ℤ S) ≤ w ^ (p.ramificationIdx' w) := by
  by_contra h
  exact (lt_irrefl _) (Ideal.ramificationIdx'_lt h)

theorem ramifiedPowerMem (p : ℕ) (w : Ideal S) :
    (p : S) ∈ w ^ ((Ideal.span {(p : ℤ)}).ramificationIdx' w) := by
  apply ramifiedPowerMap
  have h : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.subset_span (by simp)
  simpa using Ideal.mem_map_of_mem (algebraMap ℤ S) h

end Q484.Tensor
