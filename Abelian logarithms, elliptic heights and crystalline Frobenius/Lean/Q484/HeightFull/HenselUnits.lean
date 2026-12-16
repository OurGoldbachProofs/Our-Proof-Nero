import Mathlib

namespace Q484.Height
open IsLocalRing Polynomial

variable {R Ω : Type*} [CommRing R] [HenselianLocalRing R] {N : ℕ}

private theorem hensel_nat_nonzero (hN : IsUnit (N : R)) :
    (N : ResidueField R) ≠ 0 := by
  simpa only [map_natCast] using (hN.map (residue R)).ne_zero

theorem hensel_unit_root_lift (hN : IsUnit (N : R)) (u : Rˣ)
    (a : ResidueField R) (ha : a ^ N = residue R u.val) :
    ∃ v : Rˣ, v ^ N = u ∧ residue R v.val = a := by
  have hn := hensel_nat_nonzero hN
  have h : N ≠ 0 := by intro he; subst N; simp at hn
  have h₀ : a ≠ 0 := by
    intro e
    exact (u.isUnit.map (residue R)).ne_zero (ha.symm.trans (by rw [e,zero_pow h]))
  let f : R[X] := X ^ N - C u.val
  have hf : f.Monic := monic_X_pow_sub_C _ h
  have he : aeval a f = 0 := by
    simp [f,ha,ResidueField.algebraMap_eq]
  have hd : aeval a f.derivative ≠ 0 := by
    simpa [f,derivative_X_pow] using mul_ne_zero hn (pow_ne_zero (N-1) h₀)
  have H := (HenselianLocalRing.TFAE R).out 1 2
  obtain ⟨b,hb,hba⟩ := H.mp
    (inferInstance : HenselianLocalRing R) f hf a he hd
  have hp : b ^ N = u.val := by simpa [f,IsRoot.def,sub_eq_zero] using hb
  have hu : IsUnit b := (isUnit_pow_iff h).mp (hp.symm ▸ u.isUnit)
  exact ⟨hu.unit,Units.ext hp,hba⟩

variable [IsSepClosed (ResidueField R)]

theorem hensel_unit_root (hN : IsUnit (N : R)) (u : Rˣ) :
    ∃ v : Rˣ, v ^ N = u := by
  letI : NeZero (N : ResidueField R) := ⟨hensel_nat_nonzero hN⟩
  obtain ⟨a,ha⟩ := IsSepClosed.exists_pow_nat_eq (residue R u.val) N
  obtain ⟨v,hv,_⟩ := hensel_unit_root_lift hN u a ha
  exact ⟨v,hv⟩

theorem hensel_primitive_root (hN : IsUnit (N : R)) :
    ∃ v : Rˣ, IsPrimitiveRoot v.val N := by
  letI : NeZero (N : ResidueField R) := ⟨hensel_nat_nonzero hN⟩
  have h : N ≠ 0 := by intro he; subst N; simp at hN
  have hd : (cyclotomic N (ResidueField R)).degree ≠ 0 := by
    apply degree_ne_of_natDegree_ne (n := 0)
    rwa [natDegree_cyclotomic, Ne, Nat.totient_eq_zero]
  obtain ⟨a,ha⟩ := IsSepClosed.exists_root _ hd (separable_cyclotomic N (ResidueField R))
  have hp : IsPrimitiveRoot a N := isRoot_cyclotomic_iff.mp ha
  obtain ⟨v,hv,hva⟩ := hensel_unit_root_lift hN 1 a (by simp [hp.pow_eq_one])
  refine ⟨v,?_,?_⟩
  · exact congrArg Units.val hv
  · intro k hk
    apply hp.dvd_of_pow_eq_one
    rw [← hva,← map_pow,hk,map_one]

theorem hensel_root_of_unity [Field Ω] (hN : IsUnit (N : R))
    (j : R →+* Ω) (hj : Function.Injective j) (ζ : Ω) (hζ : ζ ^ N = 1) :
    ∃ v : Rˣ, v ^ N = 1 ∧ j v.val = ζ := by
  obtain ⟨v,hv⟩ := hensel_primitive_root hN
  have hp : IsPrimitiveRoot (j v.val) N := hv.map_of_injective hj
  letI : NeZero N := ⟨by intro he; subst N; simp at hN⟩
  obtain ⟨k,_,hk⟩ := hp.eq_pow_of_pow_eq_one hζ
  refine ⟨v ^ k,?_,?_⟩
  · rw [← pow_mul,mul_comm,pow_mul,show v ^ N = 1 from Units.ext hv.pow_eq_one,one_pow]
  · change j (v.val ^ k) = ζ
    rw [map_pow]
    exact hk

end Q484.Height


