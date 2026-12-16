import Mathlib

namespace Q484.Local
open scoped Pointwise
variable {K R ι κ : Type*} [Field K] [CommRing R] [Algebra K R]

def parameterDiff (e : R →ₐ[K] K) (g : ι → R) (i : ι) : R :=
  g i - algebraMap K R (e (g i))

theorem parameterDiff_ker (e : R →ₐ[K] K) (g : ι → R)
    (gen : ∀ a : R, ∃ P : MvPolynomial ι K, MvPolynomial.aeval g P = a) :
    RingHom.ker e.toRingHom ≤ Ideal.span (Set.range (parameterDiff e g)) := by
  let I := Ideal.span (Set.range (parameterDiff e g))
  let q := Ideal.Quotient.mkₐ K I
  have eq : q.comp (MvPolynomial.aeval g) =
      ((Algebra.ofId K (R ⧸ I)).comp e).comp (MvPolynomial.aeval g) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    change q (g i) = algebraMap K (R ⧸ I) (e (g i))
    rw [← q.commutes, ← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  intro a ha
  change e a = 0 at ha
  obtain ⟨P, hP⟩ := gen a
  have h := DFunLike.congr_fun eq P
  simp only [AlgHom.comp_apply, hP, ha, map_zero] at h
  exact Ideal.Quotient.eq_zero_iff_mem.mp h

instance parameterIdeal_prime (e : R →ₐ[K] K) : (RingHom.ker e.toRingHom).IsPrime :=
  RingHom.ker_isPrime e.toRingHom

variable [Fintype ι] [Fintype κ] (S : Type*) [CommRing S] (e : R →ₐ[K] K)
  [Algebra R S] [IsLocalization (RingHom.ker e.toRingHom).primeCompl S]
  (g : ι → R) (p : κ → R)
  (gen : ∀ a : R, ∃ P : MvPolynomial ι K, MvPolynomial.aeval g P = a)
  (h : (RingHom.ker e.toRingHom).map (algebraMap R S) ≤
    (Ideal.span (Set.range (parameterDiff e p))).map (algebraMap R S) ⊔
      ((RingHom.ker e.toRingHom).map (algebraMap R S)) ^ 2)

include S gen h in
theorem parameterIdeal_expansion (i : ι) :
    ∃ d : R, e d ≠ 0 ∧ ∃ b : κ → R, ∃ c : ι → ι → R,
      d * parameterDiff e g i = (∑ j, b j * parameterDiff e p j) +
        ∑ j, ∑ k, c j k * parameterDiff e g j * parameterDiff e g k := by
  have hi : parameterDiff e g i ∈ RingHom.ker e.toRingHom := by
    change e (parameterDiff e g i) = 0
    simp [parameterDiff]
  have hm := h (Ideal.mem_map_of_mem (algebraMap R S) hi)
  rw [← Ideal.map_pow, ← Ideal.map_sup] at hm
  obtain ⟨d, hd, hdi⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (RingHom.ker e.toRingHom).primeCompl S _ _).mp hm
  obtain ⟨a, ha, z, hz, heq⟩ := Submodule.mem_sup.mp hdi
  rw [pow_two] at hz
  have hg := parameterDiff_ker e g gen
  have hz' := Ideal.mul_mono hg hg hz
  have hr : Set.range (parameterDiff e g) * Set.range (parameterDiff e g) =
      Set.range (fun t : ι × ι => parameterDiff e g t.1 * parameterDiff e g t.2) := by
    ext u
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
      exact ⟨(j,k), rfl⟩
    · rintro ⟨⟨j,k⟩, rfl⟩
      exact ⟨_, ⟨j,rfl⟩, _, ⟨k,rfl⟩, rfl⟩
  rw [Ideal.span_mul_span, hr] at hz'
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp ha
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hz'
  refine ⟨d, hd, b, fun j k => c (j,k), ?_⟩
  rw [← heq, hb, ← hc, Fintype.sum_prod_type]
  simp only [mul_assoc]

include S gen h in
theorem parameterIdeal_eval (i : ι) :
    ∃ d : R, e d ≠ 0 ∧ ∃ c : ι → ι → R, ∀ x : R →ₐ[K] K,
      (∀ j, x (p j) = e (p j)) →
      x d * (x (g i) - e (g i)) =
        ∑ j, ∑ k, x (c j k) * (x (g j) - e (g j)) * (x (g k) - e (g k)) := by
  obtain ⟨d, hd, b, c, hc⟩ := parameterIdeal_expansion S e g p gen h i
  refine ⟨d, hd, c, fun x hx => ?_⟩
  simpa [parameterDiff, map_sum, hx] using congrArg x hc

omit [Fintype κ] in
theorem parameterIdeal_of_cotangent {T : Type*} [CommRing T] (m J : Ideal T)
    (v : κ → m) (hv : ∀ j, (v j : T) ∈ J)
    (hs : Submodule.span T (Set.range (fun j => m.toCotangent (v j))) = ⊤) :
    m ≤ J ⊔ m ^ 2 := by
  let N := Submodule.comap m.subtype J
  have hl : Submodule.span T (Set.range (fun j => m.toCotangent (v j))) ≤
      N.map m.toCotangent := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact ⟨v j, hv j, rfl⟩
  rw [hs] at hl
  intro a ha
  obtain ⟨b, hb, he⟩ := hl (show m.toCotangent ⟨a, ha⟩ ∈ ⊤ from trivial)
  have hd : a - (b : T) ∈ m ^ 2 := m.toCotangent_eq.mp he.symm
  exact Submodule.mem_sup.mpr ⟨b, hb, _, hd, by abel⟩

def parameterIdeal_class (j : κ) :
    (RingHom.ker e.toRingHom).map (algebraMap R S) :=
  ⟨algebraMap R S (parameterDiff e p j), Ideal.mem_map_of_mem _ (by
    change e (parameterDiff e p j) = 0
    simp [parameterDiff])⟩

omit [Fintype κ] in
theorem parameterIdeal_of_span
    (hs : Submodule.span S (Set.range (fun j =>
      ((RingHom.ker e.toRingHom).map (algebraMap R S)).toCotangent
        (parameterIdeal_class S e p j))) = ⊤) :
    (RingHom.ker e.toRingHom).map (algebraMap R S) ≤
    (Ideal.span (Set.range (parameterDiff e p))).map (algebraMap R S) ⊔
      ((RingHom.ker e.toRingHom).map (algebraMap R S)) ^ 2 := by
  apply parameterIdeal_of_cotangent _ _ (parameterIdeal_class S e p) _ hs
  intro j
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩)
end Q484.Local
