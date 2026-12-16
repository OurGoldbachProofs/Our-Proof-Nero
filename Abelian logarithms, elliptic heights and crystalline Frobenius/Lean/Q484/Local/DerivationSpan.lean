import Q484.Local.ParameterIdeal

namespace Q484.Local

variable {K R κ : Type*} [Field K] [CommRing R] [Algebra K R]

/-- Separating an element of the point ideal modulo the parameters and the
square produces a tangent derivation annihilating every parameter. -/
theorem parameterIdeal_of_derivation (e : R →ₐ[K] K) (p : κ → R)
    [Module R K] (he : ∀ a : R, ∀ b : K, a • b = e a * b)
    (h : ∀ D : Derivation K R K, (∀ j, D (p j) = 0) → D = 0) :
    RingHom.ker e.toRingHom ≤ Ideal.span (Set.range (parameterDiff e p)) ⊔
      (RingHom.ker e.toRingHom) ^ 2 := by
  let m := RingHom.ker e.toRingHom
  let I := Ideal.span (Set.range (parameterDiff e p)) ⊔ m ^ 2
  let q := Ideal.Quotient.mkₐ K I
  let L : R →ₗ[K] R := LinearMap.id - (Algebra.linearMap K R).comp e.toLinearMap
  have hL (a : R) : L a = a - algebraMap K R (e a) := rfl
  have hm (a : R) : L a ∈ m := by
    change e (L a) = 0
    simp [hL]
  intro z hz
  change e z = 0 at hz
  change z ∈ I
  by_contra hn
  have hq : q z ≠ 0 := fun H => hn (Ideal.Quotient.eq_zero_iff_mem.mp H)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero K hq
  let F := φ.comp q.toLinearMap
  have hF (a : R) (ha : a ∈ I) : F a = 0 := by
    change φ (q a) = 0
    rw [show q a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  let D : Derivation K R K :=
    { toLinearMap := F.comp L
      map_one_eq_zero' := by
        change F (L 1) = 0
        simp [hL]
      leibniz' := by
        intro a b
        change F (L (a*b)) = a • F (L b) + b • F (L a)
        have hprod : L a * L b ∈ I := by
          apply (show m ^ 2 ≤ I from le_sup_right)
          rw [pow_two]
          exact Ideal.mul_mem_mul (hm a) (hm b)
        have hid : L (a*b) = e a • L b + e b • L a + L a * L b := by
          simp only [hL, Algebra.smul_def, map_mul]
          ring
        rw [hid, map_add, hF _ hprod, add_zero, map_add, map_smul, map_smul, he a, he b]
        rfl }
  have hD := h D (fun j => hF (L (p j))
    ((show Ideal.span (Set.range (parameterDiff e p)) ≤ I from le_sup_left)
      (Ideal.subset_span ⟨j, rfl⟩)))
  have hzero : F (L z) = 0 := DFunLike.congr_fun hD z
  rw [hL, hz, map_zero, sub_zero] at hzero
  exact hφ hzero

theorem parameterIdeal_map_of_derivation (S : Type*) [CommRing S] [Algebra R S]
    (e : R →ₐ[K] K) (p : κ → R)
    [Module R K] (he : ∀ a : R, ∀ b : K, a • b = e a * b)
    (h : ∀ D : Derivation K R K, (∀ j, D (p j) = 0) → D = 0) :
    (RingHom.ker e.toRingHom).map (algebraMap R S) ≤
    (Ideal.span (Set.range (parameterDiff e p))).map (algebraMap R S) ⊔
      ((RingHom.ker e.toRingHom).map (algebraMap R S)) ^ 2 := by
  rw [← Ideal.map_pow, ← Ideal.map_sup]
  exact Ideal.map_mono (parameterIdeal_of_derivation e p he h)

theorem parameterIdeal_of_additive (e : R →ₐ[K] K) (p : κ → R)
    (h : ∀ D : R →+ K, (∀ a, D (algebraMap K R a) = 0) →
      (∀ f g, D (f*g) = e f * D g + D f * e g) →
      (∀ j, D (p j) = 0) → ∀ f, D f = 0) :
    RingHom.ker e.toRingHom ≤ Ideal.span (Set.range (parameterDiff e p)) ⊔
      (RingHom.ker e.toRingHom) ^ 2 := by
  letI : Module R K := Module.compHom K e.toRingHom
  have he : ∀ a : R, ∀ b : K, a • b = e a * b := fun _ _ => rfl
  apply parameterIdeal_of_derivation e p he
  intro D hp
  apply Derivation.ext
  apply h D.toLinearMap.toAddMonoidHom (fun a => D.map_algebraMap a) _ hp
  intro f g
  change D (f*g) = e f * D g + D f * e g
  rw [D.leibniz, he, he, mul_comm (e g)]
end Q484.Local

