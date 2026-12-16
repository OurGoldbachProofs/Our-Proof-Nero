import Q473Plus.Lie.Equations

namespace Q473Plus.Lie.Grid.Tensors
open Q473Plus.Effect.Atlas

variable {n r : ℕ} {σ : Type} (a : Tensors (Formula ℤ σ) n r)

section Scale
variable {K : Type} [Field K] (ev : MvPolynomial σ ℤ →+* K) (q : K) (p : K → Prop)
    (x : Fin n → K) (P : Fin n → Fin n → K) (Q : Fin n → Fin r → K)
    (u : Fin 3 → K)

theorem equations_div_iff (hq : q ≠ 0) :
    a.equations ev 1 (fun z => p (q ^ 2 * z))
      (fun i => x i / q) (fun i j => P i j / q)
      (fun i j => Q i j / q) (fun i => u i / q) ↔
    a.equations ev q p x P Q u := by
  have quad (b c d : K) : q ^ 2 * (b * (c / q) * (d / q)) = b * c * d := by
    field_simp <;> ring
  have lin (b c : K) : q ^ 2 * (b * (c / q)) = b * q * c := by
    field_simp <;> ring
  simp only [equations, mul_sub, mul_add, Finset.mul_sum, mul_ite, mul_zero, one_pow,
    quad, mul_one]
  simp only [lin]

theorem equations_div (hq : q ≠ 0) (h : a.equations ev q p x P Q u) :
    a.equations ev 1 (fun z => p (q ^ 2 * z))
      (fun i => x i / q) (fun i j => P i j / q)
      (fun i j => Q i j / q) (fun i => u i / q) :=
  (a.equations_div_iff ev q p x P Q u hq).mpr h

end Scale

theorem equations_map {R S : Type} [CommRing R] [CommRing S]
    (ev : MvPolynomial σ ℤ →+* R) (q : R) (p : R → Prop)
    (x : Fin n → R) (P : Fin n → Fin n → R) (Q : Fin n → Fin r → R)
    (u : Fin 3 → R) (f : R →+* S) (p' : S → Prop) (hp : ∀ z, p z → p' (f z))
    (h : a.equations ev q p x P Q u) :
    a.equations (f.comp ev) (f q) p' (f ∘ x)
      (fun i j => f (P i j)) (fun i j => f (Q i j)) (f ∘ u) := by
  refine ⟨fun k => ?_, fun k j => ?_, ?_⟩
  · simpa only [map_sum, map_sub, map_mul, Function.comp_apply, RingHom.comp_apply]
      using hp _ (h.1 k)
  · simpa only [map_sum, map_sub, map_add, map_mul, map_pow, apply_ite f, map_zero,
      Function.comp_apply, RingHom.comp_apply] using hp _ (h.2.1 k j)
  · simpa only [map_sum, map_sub, map_mul, map_pow, Function.comp_apply, RingHom.comp_apply]
      using hp _ h.2.2

end Q473Plus.Lie.Grid.Tensors
