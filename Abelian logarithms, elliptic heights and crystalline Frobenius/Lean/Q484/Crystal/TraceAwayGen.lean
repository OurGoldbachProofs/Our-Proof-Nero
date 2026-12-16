import Mathlib

namespace Q484.Crystal

theorem trace_away_gen {k D : Type*} [Field k] [CommRing D] [Algebra k D]
    (η : D →ₐ[k] k) (x z : D) (hx : η x = 0) (hz : η z = 0)
    (s : D) (hs : η s ≠ 0) (A : Type*) [CommRing A] [Algebra k A]
    [Algebra D A] [IsScalarTower k D A] [IsLocalization.Away s A]
    (gen : Algebra.adjoin k ({algebraMap D A x,algebraMap D A z} : Set A) = ⊤) :
    ∀ r : D, η r = 0 → ∃ t c d : D, η t ≠ 0 ∧ t*r = c*x + d*z := by
  have lift (y : A) (hy : y ∈ Algebra.adjoin k
      ({algebraMap D A x,algebraMap D A z} : Set A)) :
      ∃ a c d : D, algebraMap D A a = y ∧ a - algebraMap k D (η a) = c*x + d*z := by
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
    · intro b hb
      rcases Set.mem_insert_iff.mp hb with rfl|hb
      · exact ⟨x,1,0,rfl,by simp [hx]⟩
      obtain rfl := Set.mem_singleton_iff.mp hb
      exact ⟨z,0,1,rfl,by simp [hz]⟩
    · intro t
      exact ⟨algebraMap k D t,0,0,(IsScalarTower.algebraMap_apply k D A t).symm,by simp⟩
    · rintro _ _ _ _ ⟨a,c,d,rfl,h⟩ ⟨b,e,f,rfl,g⟩
      refine ⟨a+b,c+e,d+f,map_add _ _ _,?_⟩
      rw [map_add,map_add]
      linear_combination h + g
    · rintro _ _ _ _ ⟨a,c,d,rfl,h⟩ ⟨b,e,f,rfl,g⟩
      refine ⟨a*b,b*c + algebraMap k D (η a)*e,b*d + algebraMap k D (η a)*f,
        map_mul _ _ _,?_⟩
      rw [map_mul,map_mul]
      linear_combination b*h + algebraMap k D (η a)*g
  intro r hr
  obtain ⟨a,c,d,ha,h⟩ := lift (algebraMap D A r) (by rw [gen]; trivial)
  obtain ⟨t,ht⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers s) A).mp ha.symm
  obtain ⟨n,hn⟩ := t.property
  change s^n = (t : D) at hn
  have nt : η (t : D) ≠ 0 := by rw [← hn,map_pow]; exact pow_ne_zero n hs
  have he := congrArg η ht
  rw [map_mul,map_mul,hr,mul_zero] at he
  have za := (mul_eq_zero.mp he.symm).resolve_left nt
  rw [za,map_zero,sub_zero] at h
  refine ⟨(t : D),t.val*c,t.val*d,nt,?_⟩
  rw [ht,h]
  ring

end Q484.Crystal

