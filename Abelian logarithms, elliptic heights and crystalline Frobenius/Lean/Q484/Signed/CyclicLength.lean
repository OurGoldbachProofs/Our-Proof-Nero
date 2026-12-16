import Mathlib

namespace Q484.Signed

open UniqueFactorizationMonoid
open scoped ENat

variable {R : Type*} [CommRing R]

theorem localized_quotient_length (M : Submonoid R) (I : Ideal R) :
    Module.length (Localization M) (LocalizedModule M (R ⧸ I)) =
      Module.length (Localization M) (Localization M ⧸ I.map (algebraMap R (Localization M))) := by
  let S := Localization M
  let J := I.map (algebraMap R S)
  let f : (R ⧸ I) →ₗ[R] (S ⧸ J) :=
    (Ideal.quotientMapₐ J (Algebra.ofId R S) (Ideal.le_comap_map : I ≤ J.comap (algebraMap R S))).toLinearMap
  have hf (x : R) : f (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J (algebraMap R S x) := rfl
  have : IsLocalizedModule M f := by
    constructor
    · intro s
      let g : S →ₐ[R] Module.End R (S ⧸ J) := Algebra.lsmul R R (S ⧸ J)
      rw [← g.commutes]
      exact (IsLocalization.map_units S s).map g
    · intro y
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨⟨x,s⟩, hs⟩ := IsLocalization.surj M z
      refine ⟨⟨Ideal.Quotient.mk I x,s⟩, ?_⟩
      change (s : R) • Ideal.Quotient.mk J z = f (Ideal.Quotient.mk I x)
      rw [hf, ← algebraMap_smul S]
      change Ideal.Quotient.mk J (algebraMap R S s.val * z) = _
      exact congrArg (Ideal.Quotient.mk J) ((mul_comm _ _).trans hs)
    · intro x y h
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [hf, hf, Ideal.Quotient.eq, ← map_sub] at h
      obtain ⟨m, hm, hd⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M S I (x-y)).mp h
      refine ⟨⟨m,hm⟩, ?_⟩
      change m • Ideal.Quotient.mk I x = m • Ideal.Quotient.mk I y
      rw [Algebra.smul_def, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
        ← map_mul, Ideal.Quotient.eq, ← mul_sub]
      exact hd
  exact ((IsLocalizedModule.iso M f).extendScalarsOfIsLocalization M S).length_eq

variable [IsDomain R] [UniqueFactorizationMonoid R] [NormalizationMonoid R] [DecidableEq R]

theorem cyclic_length {P : Ideal R} [P.IsPrime] {q a : R}
    (hq : Irreducible q) (he : P = Ideal.span {q}) (ha : a ≠ 0) :
    Module.length (Localization P.primeCompl) (LocalizedModule P.primeCompl (R ⧸ Ideal.span {a})) =
      ((normalizedFactors a).count (normalize q) : ℕ∞) := by
  rw [localized_quotient_length, Ideal.map_span, Set.image_singleton]
  let S := Localization P.primeCompl
  change Ring.ord S (algebraMap R S a) = _
  have hone : Ring.ord S (algebraMap R S q) = 1 := by
    have hmax : Ideal.map (algebraMap R S) P = IsLocalRing.maximalIdeal S :=
      Localization.AtPrime.map_eq_maximalIdeal
    have hm := congrArg (Ideal.map (algebraMap R S)) he
    rw [hm] at hmax
    rw [Ideal.map_span, Set.image_singleton] at hmax
    rw [Ring.ord, hmax, Module.length_eq_one_iff]
    rw [isSimpleModule_iff_isSimpleModule_of_algebraMap_surjective
      (S := S ⧸ IsLocalRing.maximalIdeal S) Ideal.Quotient.mk_surjective]
    let := Ideal.Quotient.field (IsLocalRing.maximalIdeal S)
    exact instIsSimpleModule _
  have hn := emultiplicity_eq_coe.mp (emultiplicity_eq_count_normalizedFactors hq ha)
  obtain ⟨b, hb⟩ := hn.1
  have hb' : b ∈ P.primeCompl := by
    change b ∉ P
    rw [he, Ideal.mem_span_singleton]
    rintro ⟨d, hd⟩
    apply hn.2
    exact ⟨d, hb.trans (by rw [hd, pow_succ, mul_assoc])⟩
  have hu : IsUnit (algebraMap R S b) := IsLocalization.map_units S (⟨b,hb'⟩ : P.primeCompl)
  have hne : algebraMap R S q ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective S P.primeCompl_le_nonZeroDivisors)).mpr hq.ne_zero
  conv_lhs => rw [hb, map_mul, map_pow, Ring.ord_mul_of_isUnit_right hu,
    Ring.ord_pow (mem_nonZeroDivisors_of_ne_zero hne), hone]
  simp

end Q484.Signed
