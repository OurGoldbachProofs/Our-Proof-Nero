import Q484.Crystal.TraceSecant
import Q484.Crystal.TraceMaximalPair
import Q484.Crystal.TraceAffineSupport

namespace Q484.Crystal
open IsLocalRing

private theorem trace_span_unit {S : Type*} [CommRing S] (a b x y : S)
    (ha : IsUnit a) (h : a*x+b*y = 0) :
    (Ideal.span ({x,y} : Set S)).IsPrincipal := by
  have hxy : x ∈ Ideal.span ({y} : Set S) := by
    obtain ⟨z,rfl⟩ := ha
    rw [Ideal.mem_span_singleton]
    refine ⟨-(↑z⁻¹ : S)*b,?_⟩
    calc
      x = (↑z⁻¹ : S) * ((z : S) * x) := by rw [← mul_assoc,Units.inv_mul,one_mul]
      _ = _ := by rw [eq_neg_of_add_eq_zero_left h]; ring
  have e : Ideal.span ({x,y} : Set S) = Ideal.span ({y} : Set S) := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl|hz
      · exact hxy
      exact Ideal.subset_span hz
    exact Ideal.span_mono (by simp)
  rw [e]
  infer_instance

theorem trace_pair_principal {R S : Type*} [CommRing R] [CommRing S]
    (m : Ideal R) [m.IsPrime] [Algebra R S] [IsLocalization.AtPrime S m] [IsLocalRing S]
    (x y : R) (hm : m = Ideal.span ({x,y} : Set R))
    (h : ∃ a b : R, a*x+b*y=0 ∧ (a ∉ m ∨ b ∉ m)) :
    (maximalIdeal S).IsPrincipal := by
  obtain ⟨a,b,he,hu⟩ := h
  have eq := congrArg (algebraMap R S) he
  rw [map_add,map_mul,map_mul,map_zero] at eq
  have unit (r : R) (hr : r ∉ m) : IsUnit (algebraMap R S r) :=
    IsLocalization.map_units S (⟨r,hr⟩ : m.primeCompl)
  have em := IsLocalization.AtPrime.map_eq_maximalIdeal m S
  rw [hm,Ideal.map_span,Set.image_insert_eq,Set.image_singleton] at em
  rw [← em]
  rcases hu with ha|hb
  · exact trace_span_unit _ _ _ _ (unit a ha) eq
  rw [Set.pair_comm]
  exact trace_span_unit _ _ _ _ (unit b hb) (by rw [add_comm]; exact eq)

end Q484.Crystal
