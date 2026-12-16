import Q484.HeightFull.EtaleLift
namespace Q484.Height
open NumberField IsLocalRing Algebra
open scoped TensorProduct
variable {O : Type} [CommRing O] [HenselianLocalRing O]

theorem integral_etale_lift {A : Type} [CommRing A] [Algebra.FinitePresentation ℤ A]
    (v : Ideal A) [v.IsPrime] [Algebra.IsEtaleAt ℤ v]
    (φ : A →+* ResidueField O) (hv : ∀ x, φ x = 0 ↔ x ∈ v) :
    ∃ base : A →+* O, ∀ x, residue O (base x) = φ x := by
  obtain ⟨f,hf,hs⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := ℤ) v
  let g : A →ₐ[ℤ] ResidueField O := { φ with commutes' := by intro n; simp }
  have hu : IsUnit (g f) := isUnit_iff_ne_zero.mpr (mt (hv f).mp hf)
  let χ : Localization.Away f →ₐ[ℤ] ResidueField O :=
    IsLocalization.Away.liftAlgHom f (f := g) hu
  let ι := Algebra.TensorProduct.includeRight (R := ℤ) (A := O) (B := Localization.Away f)
  obtain ⟨ψ,hψ⟩ := etale_lift
    (Algebra.TensorProduct.liftEquivRight ℤ O (Localization.Away f) (ResidueField O) χ)
  refine ⟨ψ.toRingHom.comp (ι.toRingHom.comp (algebraMap A (Localization.Away f))),?_⟩
  intro x
  refine (hψ (ι (algebraMap A (Localization.Away f) x))).trans ?_
  refine (DFunLike.congr_fun ((Algebra.TensorProduct.liftEquivRight ℤ O
    (Localization.Away f) (ResidueField O)).symm_apply_apply χ)
    (algebraMap A (Localization.Away f) x)).trans ?_
  unfold χ
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]

theorem integral_etale_base {K : Type} [Field K] [NumberField K]
    [IsAlgClosed (ResidueField O)] (l : ℕ) [Fact l.Prime] [CharP (ResidueField O) l]
    (v : Ideal (𝓞 K)) [v.IsMaximal] [v.LiesOver (Ideal.span {(l : ℤ)})]
    [Algebra.IsEtaleAt ℤ v] :
    ∃ base : 𝓞 K →+* O, v = Ideal.comap base (maximalIdeal O) := by
  let : Field (𝓞 K ⧸ v) := Ideal.Quotient.field v
  have : CharP (𝓞 K ⧸ v) l := by
    constructor
    intro n
    rw [← map_natCast (Ideal.Quotient.mk v), Ideal.Quotient.eq_zero_iff_mem]
    simpa only [map_natCast, Nat.cast_id, Ideal.mem_span_singleton, Int.natCast_dvd_natCast,
      eq_intCast, Int.cast_natCast] using
      (Ideal.mem_of_liesOver v (Ideal.span {(l : ℤ)}) (n : ℤ)).symm
  let := ZMod.algebra (𝓞 K ⧸ v) l
  let := ZMod.algebra (ResidueField O) l
  let j : (𝓞 K ⧸ v) →ₐ[ZMod l] ResidueField O := IsAlgClosed.lift
  let φ := j.toRingHom.comp (Ideal.Quotient.mk v)
  have hv (x) : φ x = 0 ↔ x ∈ v := by
    change j (Ideal.Quotient.mk v x) = 0 ↔ _
    rw [map_eq_zero_iff j j.injective,Ideal.Quotient.eq_zero_iff_mem]
  have : Algebra.FinitePresentation ℤ (𝓞 K) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨base,h⟩ := integral_etale_lift v φ hv
  refine ⟨base,?_⟩
  ext x
  rw [Ideal.mem_comap, ← residue_eq_zero_iff,h,hv]

end Q484.Height
