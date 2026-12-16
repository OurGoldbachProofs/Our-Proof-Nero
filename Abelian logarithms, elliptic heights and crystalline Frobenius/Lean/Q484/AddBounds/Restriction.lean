import Q484.Quant.Loss
import Q484.Division.LocalRing

namespace Q484.AddBounds
open NumberField IsDedekindDomain

/-- A p-adic extension has the rational p-adic normalization. Finite places
in the product formula instead use the absolute norm of the prime ideal. -/
theorem finitePlace_restriction (K : Type*) [Field K] [NumberField K]
    (p : ℕ) [hp : Fact p.Prime] (L : Type*) [NormedField L]
    [NormedAlgebra ℚ_[p] L] [Algebra K L] :
    ∃ v : FinitePlace K, ∃ t : ℝ, 0 < t ∧ ∀ z : K, ‖algebraMap K L z‖ = (v z) ^ t := by
  let f : AbsoluteValue K ℝ := NumberField.place (algebraMap K L)
  have hu : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have hna : IsNonarchimedean f := by
    intro a b
    change ‖algebraMap K L (a+b)‖ ≤ max ‖algebraMap K L a‖ ‖algebraMap K L b‖
    rw [map_add]
    simpa [dist_eq_norm_sub] using IsUltrametricDist.dist_triangle_max
      (algebraMap K L a + algebraMap K L b) (algebraMap K L b) 0
  have hnt : f.IsNontrivial := by
    refine ⟨(p : K), Nat.cast_ne_zero.mpr hp.out.ne_zero, ne_of_lt ?_⟩
    change ‖algebraMap K L (p : K)‖ < 1
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] L) p, norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hi (a : 𝓞 K) : f (algebraMap (𝓞 K) K a) ≤ 1 := by
    apply Q484.Quant.integral_norm_le_one
    exact IsIntegral.map (IsScalarTower.toAlgHom ℤ K L) (RingOfIntegers.isIntegral_coe a)
  let q : Ideal (𝓞 K) :=
    { carrier := {a | f (algebraMap (𝓞 K) K a) < 1}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        change f (algebraMap (𝓞 K) K (a+b)) < 1
        rw [map_add]
        exact (hna _ _).trans_lt (max_lt ha hb)
      smul_mem' := by
        intro a b hb
        change f (algebraMap (𝓞 K) K (a*b)) < 1
        rw [map_mul, map_mul]
        exact (mul_le_of_le_one_left (f.nonneg _) (hi a)).trans_lt hb }
  have hq : q.IsPrime := by
    constructor
    · intro he
      have hm : (1 : 𝓞 K) ∈ q := he.symm ▸ Submodule.mem_top
      change f (algebraMap (𝓞 K) K 1) < 1 at hm
      simp at hm
    · intro a b hab
      change f (algebraMap (𝓞 K) K (a*b)) < 1 at hab
      rw [map_mul, map_mul] at hab
      by_contra! hn
      exact hab.not_ge (one_le_mul_of_one_le_of_one_le (le_of_not_gt hn.1) (le_of_not_gt hn.2))
  have hpm : (p : 𝓞 K) ∈ q := by
    change ‖algebraMap K L (algebraMap (𝓞 K) K (p : 𝓞 K))‖ < 1
    rw [map_natCast, map_natCast, ← map_natCast (algebraMap ℚ_[p] L) p, norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hne : q ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at hpm
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero hpm
  let w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨q,hq,hne⟩
  let v := FinitePlace.mk w
  have hvn : v.val.IsNontrivial := by
    refine ⟨(p : K), Nat.cast_ne_zero.mpr hp.out.ne_zero, ne_of_lt ?_⟩
    have ht := (FinitePlace.norm_lt_one_iff_mem K w (p : 𝓞 K)).mpr hpm
    rw [map_natCast] at ht
    exact ht
  have hv : f.IsEquiv v.val := by
    by_contra hn
    obtain ⟨x,hx,hv⟩ := AbsoluteValue.exists_one_lt_lt_one_of_not_isEquiv hnt hvn hn
    have hv' : w.valuation K x ≤ 1 := by
      have h : FinitePlace.mk w x ≤ 1 := hv.le
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at h
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (HeightOneSpectrum.one_lt_absNorm_nnreal w)).mp (by exact_mod_cast h)
    obtain ⟨u,hu,y,hy⟩ := (Q484.Division.valuation_le_one_iff_denominator w x).mp hv'
    have he : f (algebraMap (𝓞 K) K u) = 1 := le_antisymm (hi u) (le_of_not_gt hu)
    have hxy := congrArg f hy
    rw [map_mul,he,one_mul] at hxy
    exact hx.not_ge (hxy.le.trans (hi y))
  obtain ⟨t, ht, he⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp
    (AbsoluteValue.IsEquiv.symm hv)
  exact ⟨v,t,ht,fun z => (congrFun he z).symm⟩

end Q484.AddBounds
