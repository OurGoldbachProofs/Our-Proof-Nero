import Mathlib

namespace Q484.Curve
open Polynomial
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {F L R : Type} [Field F] [Field L] [Algebra F L] [CommRing R]

private theorem fractionAdjoin (f : R →+* L) (S : Set L)
    (hF : ∀ c : F, ∃ p q : R, f q ≠ 0 ∧ algebraMap F L c = f p / f q)
    (hS : ∀ z ∈ S, ∃ p q : R, f q ≠ 0 ∧ z = f p / f q)
    (z : L) (hz : z ∈ IntermediateField.adjoin F S) :
    ∃ p q : R, f q ≠ 0 ∧ z = f p / f q := by
  induction hz using IntermediateField.adjoin_induction with
  | mem y hy => exact hS y hy
  | algebraMap c => exact hF c
  | add y z _ _ hy hz =>
    obtain ⟨p,q,hq,rfl⟩ := hy
    obtain ⟨r,s,hs,rfl⟩ := hz
    refine ⟨p*s+r*q,q*s,by rw [map_mul]; exact mul_ne_zero hq hs,?_⟩
    simp only [map_add,map_mul]
    field_simp
  | mul y z _ _ hy hz =>
    obtain ⟨p,q,hq,rfl⟩ := hy
    obtain ⟨r,s,hs,rfl⟩ := hz
    exact ⟨p*r,q*s,by rw [map_mul]; exact mul_ne_zero hq hs,
      by rw [map_mul,map_mul,div_mul_div_comm]⟩
  | inv y _ hy =>
    obtain ⟨p,q,hq,rfl⟩ := hy
    by_cases hp : f p = 0
    · exact ⟨0,1,by simp,by simp [hp]⟩
    exact ⟨q,p,hp,inv_div _ _⟩

private theorem clearPrimitiveDenom {K : Type} [Field K] (f : R →+* K)
    (hf : ∀ c : K, ∃ p q : R, f q ≠ 0 ∧ c = f p / f q) (P : K[X]) :
    ∃ Q : R[X], ∃ c : K, c ≠ 0 ∧ Q.map f = C c * P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨p,c,hc,hp⟩ := hP
    obtain ⟨q,d,hd,hq⟩ := hQ
    obtain ⟨a,b,hb,hab⟩ := hf (d/c)
    have h : f a * c = f b * d := by
      rw [div_eq_div_iff hc hb] at hab
      rw [← hab,mul_comm]
    refine ⟨C a * p + C b * q, f b * d, mul_ne_zero hb hd, ?_⟩
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,map_C,map_C,hp,hq,
      ← mul_assoc,← mul_assoc,← map_mul,← map_mul,h,mul_add]
  | monomial n a =>
    obtain ⟨p,q,hq,h⟩ := hf a
    refine ⟨C p * X ^ n,f q,hq,?_⟩
    rw [Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,← C_mul_X_pow_eq_monomial,
      ← mul_assoc,← map_mul,h,mul_div_cancel₀ _ hq]

private theorem choosePrimitive (F : Type) [Field F] [CharZero F] [Algebra F L]
    (s : Finset L) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → L) (b : L), AlgebraicIndependent F x ∧
      let K := IntermediateField.adjoin F (Set.range x)
      IsIntegral K b ∧ ∀ y ∈ s, y ∈ IntermediateField.adjoin K ({b} : Set L) := by
  classical
  obtain ⟨t,ht⟩ := (AlgebraicIndependent.matroid F L).exists_isBasis (s : Set L)
  obtain ⟨hx,hts,ha⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp ht
  letI : Fintype t := (s.finite_toSet.subset hts).fintype
  let x : t → L := Subtype.val
  let K := IntermediateField.adjoin F (Set.range x)
  have halg (y : L) (hy : y ∈ s) : IsIntegral K y := by
    have hle : Algebra.adjoin F t ≤ K.toSubalgebra := by
      apply Algebra.adjoin_le
      intro z hz
      exact IntermediateField.subset_adjoin F _ ⟨⟨z,hz⟩,rfl⟩
    have h : IsAlgebraic K y := IsAlgebraic.tower_top_of_subalgebra_le hle (ha y hy)
    exact h.isIntegral
  let M := IntermediateField.adjoin K (s : Set L)
  letI : FiniteDimensional K M := IntermediateField.finiteDimensional_adjoin
    (S := (s : Set L)) halg
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨b,hb⟩ := Field.exists_primitive_element K M
  have hint : Algebra.IsAlgebraic K M :=
    IntermediateField.isAlgebraic_adjoin (S := (s : Set L)) halg
  have hi : IsIntegral K b := (hint.isAlgebraic b).isIntegral
  refine ⟨t,inferInstance,x,M.val b,hx,hi.map M.val,?_⟩
  intro y hy
  change y ∈ IntermediateField.adjoin K ({M.val b} : Set L)
  rw [← Set.image_singleton,← IntermediateField.adjoin_map,hb]
  exact ⟨⟨y,IntermediateField.subset_adjoin K _ hy⟩,by simp,rfl⟩

theorem multiPrimitive (F : Type) [Field F] [CharZero F] {L : Type} [Field L] [Algebra F L]
    (s : Finset L) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → L) (b : L) (P : (MvPolynomial ι F)[X]),
      AlgebraicIndependent F x ∧ P.eval₂ (MvPolynomial.aeval x).toRingHom b = 0 ∧
      P.derivative.eval₂ (MvPolynomial.aeval x).toRingHom b ≠ 0 ∧
      (let K := IntermediateField.adjoin F (Set.range x)
       let u : ι → K := fun i => ⟨x i,IntermediateField.subset_adjoin F _ ⟨i,rfl⟩⟩
       ∃ c : K, c ≠ 0 ∧ P.map (MvPolynomial.aeval u).toRingHom = C c * minpoly K b) ∧
      ∀ y ∈ s, ∃ p q : (MvPolynomial ι F)[X], q.eval₂ (MvPolynomial.aeval x).toRingHom b ≠ 0 ∧
        y = p.eval₂ (MvPolynomial.aeval x).toRingHom b / q.eval₂ (MvPolynomial.aeval x).toRingHom b := by
  obtain ⟨ι,hi,x,b,hx,hb,hy⟩ := choosePrimitive F s
  let K := IntermediateField.adjoin F (Set.range x)
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let u : ι → K := fun i => ⟨x i,IntermediateField.subset_adjoin F _ ⟨i,rfl⟩⟩
  let f : MvPolynomial ι F →+* K := (MvPolynomial.aeval u).toRingHom
  let g : MvPolynomial ι F →+* L := (MvPolynomial.aeval x).toRingHom
  have hg : (algebraMap K L).comp f = g := by
    have h : K.val.comp (MvPolynomial.aeval u) = (MvPolynomial.aeval x : MvPolynomial ι F →ₐ[F] L) := by
      ext i
      simp [u]
    exact congrArg AlgHom.toRingHom h
  have frac (z : K) : ∃ p q, f q ≠ 0 ∧ z = f p / f q := by
    obtain ⟨p,q,hq,h⟩ := fractionAdjoin (F := F) g (Set.range x)
      (fun c => ⟨MvPolynomial.C c,1,by simp,by simp [g]⟩)
      (by rintro _ ⟨i,rfl⟩; exact ⟨MvPolynomial.X i,1,by simp,by simp [g]⟩) z z.property
    rw [← hg] at hq h
    refine ⟨p,q,fun h0 => hq (by simp [h0]),?_⟩
    apply (algebraMap K L).injective
    rw [map_div₀]
    exact h
  obtain ⟨P,c,hc,hP⟩ := clearPrimitiveDenom f frac (minpoly K b)
  refine ⟨ι,hi,x,b,P,hx,?_,?_,⟨c,hc,hP⟩,?_⟩
  · change P.eval₂ g b = 0
    rw [← hg,← eval₂_map,hP,← aeval_def,map_mul,minpoly.aeval,mul_zero]
  · change P.derivative.eval₂ g b ≠ 0
    rw [← hg,← eval₂_map,← derivative_map,hP,derivative_C_mul,eval₂_mul,eval₂_C]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hc)
      ((minpoly.irreducible hb).separable.aeval_derivative_ne_zero (minpoly.aeval K b))
  · intro y hys
    apply fractionAdjoin (F := K) (eval₂RingHom g b) ({b} : Set L) _ _ y (hy y hys)
    · intro z
      obtain ⟨p,q,hq,h⟩ := frac z
      refine ⟨C p,C q,?_,?_⟩
      · change (C q).eval₂ g b ≠ 0
        rw [eval₂_C,← hg,RingHom.comp_apply]
        exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr hq
      · change algebraMap K L z = (C p).eval₂ g b / (C q).eval₂ g b
        rw [eval₂_C,eval₂_C,← hg,h,map_div₀]
        rfl
    · rintro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact ⟨X,1,by simp,by simp⟩

end Q484.Curve
