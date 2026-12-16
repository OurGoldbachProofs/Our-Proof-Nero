import Mathlib

namespace Q484.Crystal

set_option maxHeartbeats 1500000 in
theorem trace_transport_short_equation {S : Type*} [CommRing S]
    (I : Ideal S) (hI : I^2 = ⊥) (A B A' B' α β t X Y : S)
    (hα : α ∈ I) (hβ : β ∈ I) (ht : t ∈ I)
    (h : 3*t = A*β)
    (hA : A'-A = -4*α*A-6*β*B) (hB : B'-B = -6*α*B-A*t)
    (hY : Y^2 = 4*X^3-A*X-B) :
    let X' := X-2*β*X^2-2*α*X+t
    let Y' := (1-3*α-3*β*X)*Y
    Y'^2 = 4*X'^3-A'*X'-B' := by
  have vanish {u v : S} (hu : u ∈ I) (hv : v ∈ I) : u*v = 0 := by
    have w : u*v ∈ I^2 := by rw [pow_two]; exact Ideal.mul_mem_mul hu hv
    rw [hI] at w
    exact w
  have dx : -2*β*X^2-2*α*X+t ∈ I :=
    I.add_mem (I.sub_mem (Ideal.mul_mem_right _ _ (I.mul_mem_left _ hβ))
      (Ideal.mul_mem_right _ _ (I.mul_mem_left _ hα))) ht
  have dy : 3*α+3*β*X ∈ I :=
    I.add_mem (I.mul_mem_left _ hα) (Ideal.mul_mem_right _ _ (I.mul_mem_left _ hβ))
  have da : A'-A ∈ I := by
    rw [hA]
    exact I.sub_mem (Ideal.mul_mem_right _ _ (I.mul_mem_left _ hα))
      (Ideal.mul_mem_right _ _ (I.mul_mem_left _ hβ))
  dsimp only
  rw [mul_pow, hY]
  linear_combination (4*X^3-A*X-B) * vanish dy dy -
    (12*X+4*(-2*β*X^2-2*α*X+t)) * vanish dx dx + vanish da dx +
    X * hA + hB - 4*X^2 * h

end Q484.Crystal
