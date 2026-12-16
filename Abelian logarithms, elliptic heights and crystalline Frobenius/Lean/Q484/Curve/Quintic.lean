import Mathlib

namespace Q484.Curve
open Polynomial

noncomputable def descentQuintic (R : Type*) [CommRing R] : R[X] := X ^ 5 - X ^ 3 - 1

theorem descentQuinticMonic (R : Type*) [CommRing R] [Nontrivial R] :
    (descentQuintic R).Monic := by
  unfold descentQuintic
  rw [sub_sub]
  apply monic_X_pow_sub
  apply lt_of_le_of_lt (degree_add_le _ _)
  norm_num

theorem descentQuinticDegree (R : Type*) [CommRing R] [Nontrivial R] :
    (descentQuintic R).natDegree = 5 := by
  unfold descentQuintic
  rw [sub_sub, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  apply lt_of_le_of_lt (natDegree_add_le _ _)
  norm_num

private lemma bitOne {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact (h rfl).elim
  · rfl

theorem descentQuinticModTwo : Irreducible (descentQuintic (ZMod 2)) := by
  have hn : descentQuintic (ZMod 2) ≠ 1 := by
    intro eq
    have h := descentQuinticDegree (ZMod 2)
    simp [eq] at h
  rw [(descentQuinticMonic _).irreducible_iff_lt_natDegree_lt hn]
  intro q hq hd hdvd
  rw [Finset.mem_Ioc, descentQuinticDegree] at hd
  have h0 : q.coeff 0 = 1 := by
    apply bitOne
    intro he
    obtain ⟨g, hg⟩ := hdvd
    have hh := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) hg
    simp [descentQuintic, mul_coeff_zero, he] at hh
  have h1 : q.eval 1 ≠ 0 := by
    intro he
    obtain ⟨g, hg⟩ := hdvd
    have hh := congrArg (fun p : (ZMod 2)[X] => p.eval 1) hg
    simp [descentQuintic, he] at hh
  have two : (1 : ZMod 2) + 1 = 0 := by decide
  rcases (show q.natDegree = 1 ∨ q.natDegree = 2 by omega) with d | d
  · apply h1
    rw [hq.eq_X_add_C d, h0]
    simp [two]
  have qform : q = 1 + C (q.coeff 1) * X + X ^ 2 := by
    have hc := hq.coeff_natDegree
    rw [d] at hc
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow, d]
    simp [Finset.sum_range_succ, hc, h0]
  have hc : q.coeff 1 = 1 := by
    apply bitOne
    intro he
    apply h1
    rw [qform, he]
    simp [two]
  rw [hc, C_1, one_mul] at qform
  have twoX : (1 : (ZMod 2)[X]) + 1 = 0 := by
    simpa using congrArg (C : ZMod 2 →+* (ZMod 2)[X]) two
  have cert : X * descentQuintic (ZMod 2) - q * ((X - 1) * (X ^ 3 + 1 - X)) = 1 := by
    rw [qform, descentQuintic]
    calc
      _ = (1 : (ZMod 2)[X]) - (1 + 1) * X := by ring
      _ = 1 := by rw [twoX, zero_mul, sub_zero]
  have hu : q ∣ 1 := cert ▸ (show q ∣ X * descentQuintic (ZMod 2) -
      q * ((X - 1) * (X ^ 3 + 1 - X)) from
      dvd_sub (dvd_mul_of_dvd_right hdvd _) (dvd_mul_right _ _))
  have eq := hq.eq_one_of_isUnit (isUnit_of_dvd_one hu)
  simp [eq] at d

theorem descentQuinticInt : Irreducible (descentQuintic ℤ) := by
  apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ (descentQuinticMonic ℤ)
  simpa [descentQuintic] using descentQuinticModTwo

theorem descentQuinticRat : Irreducible (descentQuintic ℚ) := by
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (descentQuinticMonic ℤ).isPrimitive).mp descentQuinticInt
  simpa [descentQuintic] using h

instance descentQuinticFact : Fact (Irreducible (descentQuintic ℚ)) :=
  ⟨descentQuinticRat⟩

abbrev DescentField := AdjoinRoot (descentQuintic ℚ)
noncomputable def descentTheta : DescentField := AdjoinRoot.root (descentQuintic ℚ)

theorem descentFieldDegree : Module.finrank ℚ DescentField = 5 :=
  finrank_quotient_span_eq_natDegree.trans (descentQuinticDegree ℚ)

theorem descentThetaRelation : descentTheta ^ 5 = descentTheta ^ 3 + 1 := by
  have h := AdjoinRoot.mk_self (f := descentQuintic ℚ)
  rw [show descentQuintic ℚ = X ^ 5 - X ^ 3 - 1 from rfl] at h
  rw [map_sub, map_sub, map_pow, map_pow, map_one, AdjoinRoot.mk_X] at h
  exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp h)).trans (add_comm _ _)

end Q484.Curve



