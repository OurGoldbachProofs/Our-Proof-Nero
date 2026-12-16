import Mathlib

namespace Q484.Crystal

theorem trace_transport_derivation_quotient {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (d : Derivation R A A) (I : Ideal A) (hd : ∀ x ∈ I, d x ∈ I) :
    ∃ δ : Derivation R (A ⧸ I) (A ⧸ I),
      ∀ x, δ (Ideal.Quotient.mk I x) = Ideal.Quotient.mk I (d x) := by
  let q := Ideal.Quotient.mkₐ R I
  have sur : Function.Surjective q := fun z => Ideal.Quotient.mk_surjective z
  choose r hr using sur
  have sur : Function.Surjective q := fun z => ⟨r z, hr z⟩
  let F : A ⧸ I → A ⧸ I := fun z => q (d (r z))
  have e (x : A) : F (q x) = q (d x) := by
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    exact hd _ (Ideal.Quotient.eq.mp (hr (q x)))
  let L : (A ⧸ I) →ₗ[R] (A ⧸ I) :=
    { toFun := F
      map_add' := by
        intro x y
        obtain ⟨a,rfl⟩ := sur x
        obtain ⟨b,rfl⟩ := sur y
        rw [← map_add, e, e, e, map_add, map_add]
      map_smul' := by
        intro c x
        obtain ⟨a,rfl⟩ := sur x
        change F (c • q a) = c • F (q a)
        rw [← map_smul, e, e]
        change q (d.toLinearMap (c • a)) = c • q (d.toLinearMap a)
        rw [map_smul, map_smul] }
  refine ⟨Derivation.mk' L ?_, fun x => e x⟩
  intro x y
  obtain ⟨a,rfl⟩ := sur x
  obtain ⟨b,rfl⟩ := sur y
  change F (q a * q b) = q a * F (q b) + q b * F (q a)
  rw [← map_mul, e, e, e, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]

theorem trace_transport_matrix_derivation (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    [Algebra ℤ_[p] A] (d : Derivation ℤ_[p] A A) (n : ℕ) :
    ∃ δ : Derivation ℤ_[p] (A ⧸ (Ideal.span {(p:A)})^(n+1)) (A ⧸ (Ideal.span {(p:A)})^(n+1)),
      ∀ x, δ (Ideal.Quotient.mk ((Ideal.span {(p:A)})^(n+1)) x) =
        Ideal.Quotient.mk ((Ideal.span {(p:A)})^(n+1)) (d x) := by
  apply trace_transport_derivation_quotient d
  intro x hx
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx ⊢
  obtain ⟨y,rfl⟩ := hx
  have h := d.map_algebraMap ((p : ℤ_[p])^(n+1))
  rw [map_pow, map_natCast] at h
  rw [Derivation.leibniz, h, smul_zero, add_zero, smul_eq_mul]
  exact dvd_mul_right _ _

end Q484.Crystal



