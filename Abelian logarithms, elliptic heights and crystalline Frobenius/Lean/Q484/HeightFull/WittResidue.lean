import Q484.HeightFull.AlgebraicLocal

namespace Q484.Height
open IsLocalRing Polynomial

variable (l : ℕ) [Fact l.Prime] {k : Type*} [Field k] [CharP k l]
    [Algebra (ZMod l) k] [Algebra.IsAlgebraic (ZMod l) k]

theorem witt_teich_integral (a : k) : IsIntegral ℤ (WittVector.teichmuller l a) := by
  by_cases ha : a = 0
  · rw [ha,WittVector.teichmuller_zero]
    exact isIntegral_zero
  let E := Algebra.adjoin (ZMod l) ({a} : Set k)
  let : Module.Finite (ZMod l) E :=
    Algebra.finite_adjoin_simple_of_isIntegral (Algebra.IsIntegral.isIntegral a)
  let : Finite E := Module.finite_of_finite (ZMod l)
  let : Fintype Eˣ := Fintype.ofFinite Eˣ
  let b : E := ⟨a,Algebra.subset_adjoin (Set.mem_singleton _)⟩
  have hb : b ≠ 0 := fun h => ha (congrArg Subtype.val h)
  obtain ⟨c,hc⟩ := Finite.surjective_of_injective (show Function.Injective (fun x : E => b * x) from fun _ _ h => mul_left_cancel₀ hb h) 1
  let u : Eˣ := ⟨b,c,hc,(mul_comm _ _).trans hc⟩
  have he : a ^ Fintype.card Eˣ = 1 := by
    have h := congrArg (fun z : Eˣ => (z.val : k)) (show u ^ Fintype.card Eˣ = 1 from pow_card_eq_one)
    change ((↑(u ^ Fintype.card Eˣ) : E) : k) = 1 at h
    let g := E.val.toRingHom.toMonoidHom.comp (Units.coeHom E)
    change g (u ^ Fintype.card Eˣ) = 1 at h
    rw [map_pow] at h
    exact h
  apply IsIntegral.of_pow (Fintype.card_pos (α := Eˣ))
  rw [← map_pow, he, map_one]
  exact isIntegral_one

variable [IsAlgClosed k]

omit [Algebra (ZMod l) k] [Algebra.IsAlgebraic (ZMod l) k] in
theorem witt_subring_residue (R : Subalgebra ℤ (WittVector l k)) [IsLocalRing R]
    (mem : ∀ x : R, x ∈ maximalIdeal R ↔ (x : WittVector l k) ∈ maximalIdeal (WittVector l k))
    (inc : ∀ a : k, WittVector.teichmuller l a ∈ R) :
    Nonempty (ResidueField R ≃+* k) := by
  let f : R →+* k := WittVector.constantCoeff.comp R.val.toRingHom
  have hs : Function.Surjective f := fun a => ⟨⟨_,inc a⟩,rfl⟩
  have he : maximalIdeal (WittVector l k) = Ideal.span {(l : WittVector l k)} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp (WittVector.irreducible l)
  have hker : RingHom.ker f = maximalIdeal R := by
    ext x
    rw [mem,he,← WittVector.ker_constantCoeff]
    rfl
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hs)⟩

instance witt_charZero (l : ℕ) [Fact l.Prime] (k : Type*) [Field k] [CharP k l] :
    CharZero (WittVector l k) := by
  rcases CharP.exists' (WittVector l k) with h | ⟨p,hp,hp'⟩
  · exact h
  have hz := CharP.cast_eq_zero (WittVector l k) p
  have hk : (p : k) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg (WittVector.constantCoeff : WittVector l k →+* k) hz
  have he := (Nat.prime_dvd_prime_iff_eq (Fact.out : l.Prime) hp.out).mp
    ((CharP.cast_eq_zero_iff k l p).mp hk)
  exact False.elim (WittVector.p_ne_zero l k (by rwa [← he] at hz))

theorem algebraicLocal_witt_residue (k : Type*) [Field k] [CharP k l]
    [Algebra (ZMod l) k] [Algebra.IsAlgebraic (ZMod l) k] [IsAlgClosed k] :
    IsAlgClosed (ResidueField (algebraicLocal (WittVector l k))) := by
  obtain ⟨e⟩ := witt_subring_residue l (algebraicLocal (WittVector l k))
    algebraicLocal_mem (fun a => (witt_teich_integral l a).isAlgebraic)
  apply IsAlgClosed.of_exists_root
  intro P _ hp
  have hd : (P.map e.toRingHom).degree ≠ 0 := by
    rw [degree_map_eq_of_injective e.injective]
    exact (degree_pos_of_irreducible hp).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hd
  obtain ⟨y, rfl⟩ := e.surjective x
  refine ⟨y, e.injective ?_⟩
  rw [map_zero]
  change e.toRingHom (P.eval y) = 0
  rw [← eval_map_apply]
  exact hx

end Q484.Height





