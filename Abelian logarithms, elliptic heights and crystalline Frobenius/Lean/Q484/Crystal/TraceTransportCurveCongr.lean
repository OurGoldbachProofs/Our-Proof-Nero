import Mathlib

namespace Q484.Crystal
variable {R S : Type*} [CommRing R] [CommRing S]

def TraceFrobRelated (p r : ℕ) (A W : WeierstrassCurve.Affine R) : Prop :=
  W.a₁-A.a₁^(p^r) ∈ Ideal.span {(p:R)} ∧ W.a₂-A.a₂^(p^r) ∈ Ideal.span {(p:R)} ∧
  W.a₃-A.a₃^(p^r) ∈ Ideal.span {(p:R)} ∧ W.a₄-A.a₄^(p^r) ∈ Ideal.span {(p:R)} ∧
  W.a₆-A.a₆^(p^r) ∈ Ideal.span {(p:R)}

theorem TraceFrobRelated.refl (p : ℕ) (A : WeierstrassCurve.Affine R) :
    TraceFrobRelated p 0 A A := by
  simp [TraceFrobRelated]

variable {p r s : ℕ} {A W V : WeierstrassCurve.Affine R}

theorem TraceFrobRelated.trans (h : TraceFrobRelated p r A W) (k : TraceFrobRelated p s W V) :
    TraceFrobRelated p (r+s) A V := by
  have step {x y z : R} (a : y-x^(p^r) ∈ Ideal.span {(p:R)})
      (b : z-y^(p^s) ∈ Ideal.span {(p:R)}) : z-x^(p^(r+s)) ∈ Ideal.span {(p:R)} := by
    apply Ideal.Quotient.eq.mp
    rw [Ideal.Quotient.eq.mpr b, map_pow, Ideal.Quotient.eq.mpr a, pow_add, pow_mul,
      map_pow _ (x^(p^r))]
  obtain ⟨a,b,c,d,e⟩ := h
  obtain ⟨f,g,i,j,l⟩ := k
  exact ⟨step a f, step b g, step c i, step d j, step e l⟩

theorem TraceFrobRelated.map (h : TraceFrobRelated p r A W) (f : R →+* S) :
    TraceFrobRelated p r (A.map f) (W.map f) := by
  have step {x y : R} (a : y-x^(p^r) ∈ Ideal.span {(p:R)}) :
      f y-(f x)^(p^r) ∈ Ideal.span {(p:S)} := by
    obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp a
    exact Ideal.mem_span_singleton.mpr ⟨f d, by rw [← map_pow, ← map_sub, hd, map_mul, map_natCast]⟩
  obtain ⟨a,b,c,d,e⟩ := h
  exact ⟨step a, step b, step c, step d, step e⟩

end Q484.Crystal
