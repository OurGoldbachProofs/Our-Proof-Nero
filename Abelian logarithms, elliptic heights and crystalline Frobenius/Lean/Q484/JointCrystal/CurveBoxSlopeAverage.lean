import Q484.Height.VectorTorsion

namespace Q484.JointCrystal
open Q484.Height

theorem curveBoxSlopeAverage {K G : Type} [Field K] [CharZero K] [AddCommGroup G]
    (N : ℕ) (card : 0 < Nat.card (killedBy N G))
    (m : G → G → K) (R : G) (hR : N • R ≠ 0)
    (law : ∀ P Q T : G, N • P = 0 → N • Q = 0 → N • T ≠ 0 →
      P ≠ 0 → Q ≠ 0 → P ≠ Q → P ≠ -Q →
      m P T + m Q (P+T) = m P Q + m (P+Q) T) :
    ∃ b : G → K, ∀ P Q : G, N • P = 0 → N • Q = 0 →
      P ≠ 0 → Q ≠ 0 → P ≠ Q → P ≠ -Q →
      b (P+Q) = b P + b Q - m P Q := by
  classical
  letI : Finite (killedBy N G) := Nat.finite_of_card_ne_zero card.ne'
  letI := Fintype.ofFinite (killedBy N G)
  have hn : (Fintype.card (killedBy N G) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  refine ⟨fun P => (∑ t : killedBy N G, m P (R+t.val)) / Fintype.card (killedBy N G),?_⟩
  intro P Q hP hQ p q ne neg
  have step (t : killedBy N G) : N • (R+t.val) ≠ 0 := by
    have ht : N • t.val = 0 := t.property
    rwa [smul_add,ht,add_zero]
  have eq := Finset.sum_congr (Eq.refl (Finset.univ : Finset (killedBy N G)))
    (fun t _ => law P Q (R+t.val) hP hQ (step t) p q ne neg)
  have perm := Equiv.sum_comp (Equiv.addLeft (⟨P,hP⟩ : killedBy N G)) (fun t : killedBy N G => m Q (R+t.val))
  have aux : (∑ t : killedBy N G, m Q (P+(R+t.val))) = ∑ t : killedBy N G, m Q (R+t.val) := by
    rw [← perm]
    apply Finset.sum_congr rfl
    intro t _
    change m Q (P+(R+t.val)) = m Q (R+(P+t.val))
    rw [add_left_comm P R]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,aux,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at eq
  field_simp
  <;> linear_combination -eq

end Q484.JointCrystal

