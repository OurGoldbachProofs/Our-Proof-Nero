import Q484.Crystal.PDSplit

namespace Q484.Crystal
open TrivSqZeroExt
variable {S : Type*} [CommRing S] {I : Ideal S}

theorem trace_transport_dual_kernel (h : DividedPowers I) (e : S) (he : e^2 = 0)
    (rep : ∀ x ∈ I, x ∈ Ideal.span {e} → ∃ y ∈ I, x = e*y)
    (f : DualNumber S →+* S) (eval : ∀ t, f t = t.fst + e*t.snd) :
    (splitPD h S).IsSubDPIdeal (RingHom.ker f ⊓ splitIdeal I S) := by
  refine ⟨inf_le_right,?_⟩
  intro n hn t ht
  refine ⟨?_,(splitPD h S).dpow_mem hn ht.2⟩
  have hx : t.fst ∈ I := ht.2
  have hz : f t = 0 := ht.1
  have hmem : t.fst ∈ Ideal.span {e} := by
    rw [eval] at hz
    exact Ideal.mem_span_singleton.mpr ⟨-t.snd,by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left hz⟩
  obtain ⟨y,hy,eq⟩ := rep t.fst hx hmem
  change f ((splitPD h S).dpow n t) = 0
  match n with
  | 0 => exact (hn rfl).elim
  | 1 => rw [(splitPD h S).dpow_one ht.2,hz]
  | n+2 =>
    rw [eval]
    change h.dpow (n+2) t.fst + e * (h.dpow (n+1) t.fst • t.snd) = 0
    rw [eq,h.dpow_mul hy,h.dpow_mul hy,smul_eq_mul,pow_add e n 2,he,mul_zero,zero_mul,
      zero_add,pow_succ e n]
    calc
      _ = e^2 * (e^n * h.dpow (n+1) y * t.snd) := by ring
      _ = 0 := by rw [he,zero_mul]

theorem trace_transport_dual_quotient (h : DividedPowers I) (e : S) (he : e^2 = 0)
    (rep : ∀ x ∈ I, x ∈ Ideal.span {e} → ∃ y ∈ I, x = e*y)
    (f : DualNumber S →+* S) (eval : ∀ t, f t = t.fst + e*t.snd)
    (surj : Function.Surjective f) (J : Ideal S) (hj : J = (splitIdeal I S).map f) :
    ∃ k : DividedPowers J, (splitPD h S).IsDPMorphism k f := by
  have sub := trace_transport_dual_kernel h e he rep f eval
  exact ⟨_,DividedPowers.Quotient.OfSurjective.isDPMorphism (splitPD h S) surj hj sub⟩

end Q484.Crystal

