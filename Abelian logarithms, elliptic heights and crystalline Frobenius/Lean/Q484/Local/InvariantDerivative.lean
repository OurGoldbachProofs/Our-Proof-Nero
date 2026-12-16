import Q484.Local.GeneratedRadius

namespace Q484.Local

variable {K R S σ T : Type*} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S]

/-- It suffices to represent the translated tangent values of generators
by regular sections. Separation then gives a derivation of the entire
chart algebra, including all relations among its generators. -/
theorem invariantDerivative
    (X : σ → R) (gen : ∀ f : R, ∃ P : MvPolynomial σ K, MvPolynomial.aeval X P = f)
    (ev : T → R →ₐ[K] K)
    (sep : ∀ a b : R, (∀ t, ev t a = ev t b) → a = b)
    (pull : T → R →+* S) (aug : S →+* K)
    (hc : ∀ t a, pull t (algebraMap K R a) = algebraMap K S a)
    (he : ∀ t f, aug (pull t f) = ev t f)
    (v : S →+ K) (vc : ∀ a : K, v (algebraMap K S a) = 0)
    (vl : ∀ a b, v (a*b) = v a * aug b + aug a * v b)
    (reg : ∀ i, ∃ g : R, ∀ t, ev t g = v (pull t (X i))) :
    ∃ D : R →+ R, (∀ a : K, D (algebraMap K R a) = 0) ∧
      (∀ a b, D (a*b) = D a * b + a * D b) ∧
      ∀ f t, ev t (D f) = v (pull t f) := by
  have rep (f : R) : ∃ g : R, ∀ t, ev t g = v (pull t f) := by
    obtain ⟨P, rfl⟩ := gen f
    induction P using MvPolynomial.induction_on with
    | C a =>
      refine ⟨0, fun t => ?_⟩
      rw [map_zero, MvPolynomial.aeval_C, hc, vc]
    | add P Q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      refine ⟨a+b, fun t => ?_⟩
      rw [map_add, ha, hb, map_add, map_add, map_add]
    | mul_X P i hp =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := reg i
      refine ⟨a * X i + MvPolynomial.aeval X P * b, fun t => ?_⟩
      simp only [map_add, map_mul, MvPolynomial.aeval_X, vl, he, ha, hb]
  choose d hd using rep
  have hz : d 0 = 0 := by
    apply sep
    intro t
    rw [hd, map_zero, map_zero, map_zero]
  have ha (a b : R) : d (a+b) = d a + d b := by
    apply sep
    intro t
    simp only [hd, map_add]
  refine ⟨{ toFun := d, map_zero' := hz, map_add' := ha }, ?_, ?_, hd⟩
  · intro a
    change d (algebraMap K R a) = 0
    apply sep
    intro t
    rw [hd, hc, vc, map_zero]
  · intro a b
    change d (a*b) = d a * b + a * d b
    apply sep
    intro t
    simp only [hd, map_mul, vl, he, map_add]

end Q484.Local

