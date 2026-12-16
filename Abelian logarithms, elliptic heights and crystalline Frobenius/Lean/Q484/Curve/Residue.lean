import Q484.Curve.Quintic

namespace Q484.Curve
open Polynomial

instance descentResidueFact : Fact (Irreducible (descentQuintic (ZMod 2))) :=
  ⟨descentQuinticModTwo⟩

abbrev DescentResidue := AdjoinRoot (descentQuintic (ZMod 2))
abbrev DescentOrder := AdjoinRoot (descentQuintic ℤ)

theorem descentResidueCard : Nat.card DescentResidue = 32 := by
  let b := AdjoinRoot.powerBasisAux' (descentQuinticMonic (ZMod 2))
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, descentQuinticDegree]
  decide

noncomputable instance descentResidueFintype : Fintype DescentResidue :=
  Fintype.ofEquiv _ (AdjoinRoot.powerBasisAux' (descentQuinticMonic (ZMod 2))).equivFun.toEquiv.symm

theorem descentResidueFintypeCard : Fintype.card DescentResidue = 32 := by
  rw [← Nat.card_eq_fintype_card, descentResidueCard]

noncomputable def descentReduce : DescentOrder →+* DescentResidue :=
  AdjoinRoot.map (Int.castRingHom (ZMod 2)) (descentQuintic ℤ)
    (descentQuintic (ZMod 2)) (by simp [descentQuintic])

@[simp] theorem descentReduceRoot :
    descentReduce (AdjoinRoot.root (descentQuintic ℤ)) =
      AdjoinRoot.root (descentQuintic (ZMod 2)) := by
  exact AdjoinRoot.map_root _ _ _ _

theorem descentReduceSurjective : Function.Surjective descentReduce := by
  intro y
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨x, hx⟩ := hp
    obtain ⟨z, hz⟩ := hq
    exact ⟨x + z, by rw [map_add, hx, hz, map_add]⟩
  | monomial n a =>
    refine ⟨(a.val : DescentOrder) * AdjoinRoot.root (descentQuintic ℤ) ^ n, ?_⟩
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_natCast, map_pow,
      descentReduceRoot, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
    have hh := congrArg (AdjoinRoot.of (descentQuintic (ZMod 2))) (ZMod.natCast_zmod_val a)
    rw [map_natCast] at hh
    exact congrArg (fun z : DescentResidue => z * AdjoinRoot.root (descentQuintic (ZMod 2)) ^ n) hh

theorem descentReduceMk (p : ℤ[X]) :
    descentReduce (AdjoinRoot.mk (descentQuintic ℤ) p) =
      AdjoinRoot.mk (descentQuintic (ZMod 2)) (p.map (Int.castRingHom (ZMod 2))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.map_add, map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, AdjoinRoot.mk_X,
      map_mul, map_pow, descentReduceRoot, map_mul, map_pow, AdjoinRoot.mk_X]
    have hc : C a = (a : ℤ[X]) := by simp
    rw [hc, map_intCast, map_intCast, Int.coe_castRingHom,
      map_intCast (C : ZMod 2 →+* (ZMod 2)[X]), map_intCast]

theorem descentReduceZero (x : DescentOrder) : descentReduce x = 0 ↔ 2 ∣ x := by
  constructor
  · obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [descentReduceMk, AdjoinRoot.mk_eq_zero]
    rintro ⟨q, hq⟩
    have sur : Function.Surjective (Int.castRingHom (ZMod 2)) := by
      intro a
      exact ⟨a.val, by simp⟩
    obtain ⟨g, rfl⟩ := Polynomial.map_surjective _ sur q
    have he : (p - descentQuintic ℤ * g).map (Int.castRingHom (ZMod 2)) = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_mul, hq]
      simp [descentQuintic]
    have hd : C (2 : ℤ) ∣ p - descentQuintic ℤ * g := by
      rw [C_dvd_iff_dvd_coeff]
      intro i
      have hc := congrArg (fun r : (ZMod 2)[X] => r.coeff i) he
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
      simpa only [coeff_map, coeff_zero, Int.coe_castRingHom] using hc
    have h := map_dvd (AdjoinRoot.mk (descentQuintic ℤ)) hd
    rw [show C (2 : ℤ) = 2 by norm_num, map_ofNat, map_sub, map_mul,
      AdjoinRoot.mk_self, zero_mul, sub_zero] at h
    exact h
  · rintro ⟨z, rfl⟩
    have h : (2 : DescentResidue) = 0 := by
      simpa only [map_ofNat, map_zero] using congrArg (AdjoinRoot.of (descentQuintic (ZMod 2)))
        (show (2 : ZMod 2) = 0 by decide)
    rw [map_mul, map_ofNat, h, zero_mul]

theorem descentReduceKer : RingHom.ker descentReduce = Ideal.span {(2 : DescentOrder)} := by
  ext x
  rw [RingHom.mem_ker, descentReduceZero, Ideal.mem_span_singleton]

end Q484.Curve




