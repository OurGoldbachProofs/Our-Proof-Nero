import Mathlib

namespace Q484.Quant

open MvPolynomial

variable {ι K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

omit [CharZero K] [CharZero L] in
theorem normDegree_map (e : K →+* L) (f : MvPolynomial ι K) :
    (MvPolynomial.map e f).totalDegree = f.totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective f e.injective]

variable [Fintype (K →ₐ[ℚ] L)]

theorem conjugateProduct_fixed (f : MvPolynomial ι K) (τ : L ≃ₐ[ℚ] L) :
    MvPolynomial.map τ.toAlgHom.toRingHom
      (∏ σ : K →ₐ[ℚ] L, MvPolynomial.map σ.toRingHom f) =
        ∏ σ : K →ₐ[ℚ] L, MvPolynomial.map σ.toRingHom f := by
  let perm : Equiv.Perm (K →ₐ[ℚ] L) :=
    { toFun := fun σ => τ.toAlgHom.comp σ
      invFun := fun σ => τ.symm.toAlgHom.comp σ
      left_inv := fun σ => by ext x; exact τ.symm_apply_apply (σ x)
      right_inv := fun σ => by ext x; exact τ.apply_symm_apply (σ x) }
  rw [map_prod]
  apply Fintype.prod_equiv perm
  intro σ
  rw [MvPolynomial.map_map]
  rfl

theorem conjugateProduct_rational [IsGalois ℚ L] (f : MvPolynomial ι K) :
    ∃ q : MvPolynomial ι ℚ, MvPolynomial.map (algebraMap ℚ L) q =
      ∏ σ : K →ₐ[ℚ] L, MvPolynomial.map σ.toRingHom f := by
  classical
  let p := ∏ σ : K →ₐ[ℚ] L, MvPolynomial.map σ.toRingHom f
  let g := Function.invFun (algebraMap ℚ L)
  have hg : Function.LeftInverse g (algebraMap ℚ L) :=
    Function.leftInverse_invFun (algebraMap ℚ L).injective
  have hz : g 0 = 0 := by simpa using hg 0
  refine ⟨_, (MvPolynomial.map_mapRange_eq_iff (algebraMap ℚ L) g hz p).mpr ?_⟩
  intro m
  have hr : p.coeff m ∈ Set.range (algebraMap ℚ L) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro τ
    change τ.toAlgHom.toRingHom (p.coeff m) = p.coeff m
    rw [← coeff_map]
    exact congrArg (fun t : MvPolynomial ι L => t.coeff m) (conjugateProduct_fixed f τ)
  obtain ⟨x, hx⟩ := hr
  rw [← hx, hg x]

/-- Corollary 5.3, lines 1556–1558. The coefficient field may be nonnormal. -/
theorem conjugateProduct_descent [FiniteDimensional ℚ K] [IsAlgClosure ℚ L]
    (f : MvPolynomial ι K) (hf : f ≠ 0) {d₀ r : ℕ}
    (hd : Module.finrank ℚ K ≤ d₀) (hr : f.totalDegree ≤ r) :
    ∃ q : MvPolynomial ι ℚ, q ≠ 0 ∧ q.totalDegree ≤ d₀ * r ∧
      MvPolynomial.map (algebraMap ℚ L) q =
        ∏ σ : K →ₐ[ℚ] L, MvPolynomial.map σ.toRingHom f := by
  obtain ⟨q, hq⟩ := conjugateProduct_rational (L := L) f
  refine ⟨q, ?_, ?_, hq⟩
  · intro he
    rw [he, map_zero] at hq
    refine (Finset.prod_ne_zero_iff.mpr ?_) hq.symm
    intro σ _
    exact fun hz => hf (MvPolynomial.map_injective σ.toRingHom σ.injective
      (hz.trans (map_zero _).symm))
  · rw [← normDegree_map (algebraMap ℚ L) q, hq]
    refine (totalDegree_finsetProd _ _).trans ?_
    simp only [normDegree_map, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    apply Nat.mul_le_mul _ hr
    letI : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ
    rw [← Nat.card_eq_fintype_card, ← Field.finSepDegree_eq_of_isAlgClosed ℚ K L]
    exact (Field.finSepDegree_le_finrank ℚ K).trans hd

omit [Fintype (K →ₐ[ℚ] L)] in
theorem conjugateProduct_integral (f : MvPolynomial ι K)
    (hi : ∀ m, IsIntegral ℤ (f.coeff m)) (s : Finset (K →ₐ[ℚ] L)) (m : ι →₀ ℕ) :
    IsIntegral ℤ ((∏ σ ∈ s, MvPolynomial.map σ.toRingHom f).coeff m) := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    rw [Finset.prod_empty, coeff_one]
    split
    · exact isIntegral_one
    · exact isIntegral_zero
  | @insert σ s hσ ih =>
    rw [Finset.prod_insert hσ, coeff_mul]
    apply (integralClosure ℤ L).sum_mem
    intro a _
    rw [coeff_map]
    exact (map_isIntegral_int σ.toRingHom (hi a.1)).mul (ih a.2)

theorem conjugateProduct_integer [FiniteDimensional ℚ K] [IsAlgClosure ℚ L]
    (f : MvPolynomial ι K) (hf : f ≠ 0) (hi : ∀ m, IsIntegral ℤ (f.coeff m))
    {d₀ r : ℕ} (hd : Module.finrank ℚ K ≤ d₀) (hr : f.totalDegree ≤ r) :
    ∃ q : MvPolynomial ι ℤ, q ≠ 0 ∧ q.totalDegree ≤ d₀ * r ∧
      MvPolynomial.map (algebraMap ℤ L) q =
        ∏ σ : K →ₐ[ℚ] L, MvPolynomial.map σ.toRingHom f := by
  classical
  obtain ⟨p, hp, hdeg, he⟩ := conjugateProduct_descent (L := L) f hf hd hr
  let g := Function.invFun (algebraMap ℤ ℚ)
  have hg : Function.LeftInverse g (algebraMap ℤ ℚ) :=
    Function.leftInverse_invFun (FaithfulSMul.algebraMap_injective ℤ ℚ)
  have hz : g 0 = 0 := by simpa using hg 0
  obtain ⟨q, hq⟩ : ∃ q : MvPolynomial ι ℤ, MvPolynomial.map (algebraMap ℤ ℚ) q = p := by
    refine ⟨_, (MvPolynomial.map_mapRange_eq_iff (algebraMap ℤ ℚ) g hz p).mpr ?_⟩
    intro m
    have hm : IsIntegral ℤ (p.coeff m) := by
      apply (isIntegral_algebraMap_iff (B := L)).mp
      rw [← coeff_map, he]
      exact conjugateProduct_integral f hi _ m
    obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp hm
    rw [← hx, hg x]
  refine ⟨q, ?_, ?_, ?_⟩
  · rintro rfl
    exact hp (hq.symm.trans (map_zero _))
  · rw [← hq] at hdeg
    unfold totalDegree at hdeg
    rw [support_map_of_injective q (FaithfulSMul.algebraMap_injective ℤ ℚ)] at hdeg
    exact hdeg
  · rw [← he, ← hq, MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ L]

theorem conjugateProduct_transport {M : Type*} [Field M]
    (e : L →+* M) (q : MvPolynomial ι ℤ) (f : MvPolynomial ι K)
    (he : MvPolynomial.map (algebraMap ℤ L) q =
      ∏ σ : K →ₐ[ℚ] L, MvPolynomial.map σ.toRingHom f) :
    MvPolynomial.map (algebraMap ℤ M) q =
      ∏ σ : K →ₐ[ℚ] L, MvPolynomial.map (e.comp σ.toRingHom) f := by
  have h := congrArg (MvPolynomial.map e) he
  rw [map_prod] at h
  simp only [MvPolynomial.map_map] at h
  rwa [show e.comp (algebraMap ℤ L) = algebraMap ℤ M from Subsingleton.elim _ _] at h

end Q484.Quant
