import Mathlib

namespace Q484.Crystal

theorem trace_transport_short_nil {S U : Type*} [CommRing S] [CommRing U]
    (ι : S →+* U) (ε : S) (he : ε^2 = 0) (c c' α β t : S)
    (hα : α ∈ Ideal.span {ε}) (hβ : β ∈ Ideal.span {ε})
    (ht : t ∈ Ideal.span {ε}) (hc : c'-c ∈ Ideal.span {ε}) (X : U) :
    (-2*ι β*X^2-2*ι α*X+ι t-(ι c'-ι c))*(ι α-ι β*X)=0 := by
  let J := Ideal.span {ι ε}
  have mem {x : S} (hx : x ∈ Ideal.span {ε}) : ι x ∈ J := by
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul]
    exact Ideal.mem_span_singleton.mpr ⟨_,rfl⟩
  have h : J^2 = ⊥ := by
    rw [show J = Ideal.span {ι ε} from rfl,Ideal.span_singleton_pow,← map_pow,he,
      map_zero,Ideal.span_singleton_eq_bot.mpr rfl]
  rw [← map_sub]
  have h₁ := J.sub_mem (J.add_mem (J.sub_mem
    (J.mul_mem_right (X^2) (J.mul_mem_left (-2) (mem hβ)))
    (J.mul_mem_right X (J.mul_mem_left 2 (mem hα)))) (mem ht)) (mem hc)
  have h₂ := J.sub_mem (mem hα) (J.mul_mem_right X (mem hβ))
  have hm := Ideal.mul_mem_mul h₁ h₂
  rw [← sq,h] at hm
  exact hm

end Q484.Crystal

