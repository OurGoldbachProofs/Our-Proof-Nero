import Mathlib

namespace Q484.Crystal

theorem trace_transport_short_rates {S : Type*} [CommRing S] [Algebra ℚ S]
    (I : Ideal S) (A B A' B' : S) (h : IsUnit (A^3-27*B^2))
    (ha : A'-A ∈ I) (hb : B'-B ∈ I) :
    ∃ α β t : S, α ∈ I ∧ β ∈ I ∧ t ∈ I ∧ 3*t = A*β ∧
      A'-A = -4*α*A-6*β*B ∧ B'-B = -6*α*B-A*t := by
  have h₄ : IsUnit (4 : S) := by
    simpa only [map_ofNat] using (show IsUnit (4 : ℚ) from
      isUnit_iff_ne_zero.mpr (by norm_num)).map (algebraMap ℚ S)
  obtain ⟨r,hr⟩ : ∃ r : S, 4*(A^3-27*B^2)*r = 1 := by
    obtain ⟨v,hv⟩ := h₄.mul h
    exact ⟨↑(v⁻¹),by rw [← hv]; exact v.mul_inv⟩
  refine ⟨r*(18*B*(B'-B)-A^2*(A'-A)),r*(18*B*(A'-A)-12*A*(B'-B)),
    r*(6*A*B*(A'-A)-4*A^2*(B'-B)),
    I.mul_mem_left _ (I.sub_mem (I.mul_mem_left _ hb) (I.mul_mem_left _ ha)),
    I.mul_mem_left _ (I.sub_mem (I.mul_mem_left _ ha) (I.mul_mem_left _ hb)),
    I.mul_mem_left _ (I.sub_mem (I.mul_mem_left _ ha) (I.mul_mem_left _ hb)),?_,?_,?_⟩
  · ring
  · calc
      A'-A = 4*(A^3-27*B^2)*r*(A'-A) := by rw [hr,one_mul]
      _ = _ := by ring
  · calc
      B'-B = 4*(A^3-27*B^2)*r*(B'-B) := by rw [hr,one_mul]
      _ = _ := by ring

end Q484.Crystal

