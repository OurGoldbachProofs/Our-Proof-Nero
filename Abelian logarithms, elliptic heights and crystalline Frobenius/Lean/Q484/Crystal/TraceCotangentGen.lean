import Mathlib

namespace Q484.Crystal

theorem trace_cotangent_gen {k D : Type*} [Field k] [CommRing D] [Algebra k D]
    (η : D →ₐ[k] k) (x z : D) (hx : η x = 0) (hz : η z = 0)
    (localGen : ∀ r : D, ∃ s : D, η s ≠ 0 ∧ s*r ∈ Algebra.adjoin k ({x,z} : Set D)) :
    ∀ r : D, η r = 0 → ∃ s c d : D, η s ≠ 0 ∧ s*r = c*x + d*z := by
  have diff (t : D) (ht : t ∈ Algebra.adjoin k ({x,z} : Set D)) :
      ∃ c d : D, t - algebraMap k D (η t) = c*x + d*z := by
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ht
    · intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl|ha
      · exact ⟨1,0,by simp [hx]⟩
      obtain rfl := Set.mem_singleton_iff.mp ha
      exact ⟨0,1,by simp [hz]⟩
    · intro a
      exact ⟨0,0,by simp⟩
    · rintro a b _ _ ⟨c,d,h⟩ ⟨e,f,g⟩
      refine ⟨c+e,d+f,?_⟩
      rw [map_add,map_add]
      linear_combination h + g
    · rintro a b _ _ ⟨c,d,h⟩ ⟨e,f,g⟩
      refine ⟨b*c + algebraMap k D (η a)*e,b*d + algebraMap k D (η a)*f,?_⟩
      rw [map_mul,map_mul]
      linear_combination b*h + algebraMap k D (η a)*g
  intro r hr
  obtain ⟨s,hs,h⟩ := localGen r
  obtain ⟨c,d,he⟩ := diff (s*r) h
  exact ⟨s,c,d,hs,by simpa only [map_mul,hr,mul_zero,map_zero,sub_zero] using he⟩

end Q484.Crystal
