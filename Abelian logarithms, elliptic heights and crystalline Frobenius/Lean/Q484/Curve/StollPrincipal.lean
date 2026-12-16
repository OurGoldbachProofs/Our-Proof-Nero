import Q484.Curve.StollDVR
import Q484.Curve.StollSchemeDimension

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry IsDedekindDomain TopologicalSpace
open scoped WithZero
attribute [local instance] pointZariski
noncomputable section
set_option maxHeartbeats 1200000

section
variable {R L : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field L] [Algebra R L] [IsFractionRing R L] {p : R}

def stollPrime (hp : Irreducible p) : HeightOneSpectrum R :=
  ⟨Ideal.span {p}, (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime,
    by rw [Ne,Ideal.span_singleton_eq_bot]; exact hp.ne_zero⟩

def stollOrd (hp : Irreducible p) (a : Lˣ) : ℤ :=
  -WithZero.log ((stollPrime hp).valuation L a.val)

theorem stollOrd_mul (hp : Irreducible p) (a b : Lˣ) :
    stollOrd hp (a*b) = stollOrd hp a + stollOrd hp b := by
  unfold stollOrd
  rw [Units.val_mul,map_mul,WithZero.log_mul (by simp) (by simp)]
  omega

theorem stollOrd_normalized (hp : Irreducible p) (u : Rˣ) (n : ℕ) (r : Lˣ)
    (hr : r.val = algebraMap R L (u.val * p ^ n)) : stollOrd hp r = n := by
  have hu : (stollPrime hp).intValuation u.val = 1 := by
    apply HeightOneSpectrum.intValuation_eq_one_iff.mpr
    intro h
    exact hp.not_isUnit (isUnit_of_dvd_unit (Ideal.mem_span_singleton.mp h) u.isUnit)
  have hv : WithZero.log ((stollPrime hp).intValuation p) = -1 := by
    rw [HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ hp.ne_zero, WithZero.log_exp]
    change -(multiplicity (stollPrime hp).asIdeal (stollPrime hp).asIdeal : ℤ) = -1
    rw [multiplicity_self (FiniteMultiplicity.of_prime_left (stollPrime hp).prime
      (stollPrime hp).prime.ne_zero)]
    norm_num
  rw [stollOrd,hr,HeightOneSpectrum.valuation_of_algebraMap,map_mul,hu,one_mul,
    map_pow,WithZero.log_pow,hv,nsmul_eq_mul]
  ring

theorem stollOrd_nonneg (hp : Irreducible p) (r : Lˣ) (a : R)
    (ha : algebraMap R L a = r.val) : 0 ≤ stollOrd hp r := by
  have hn : a ≠ 0 := fun h => r.ne_zero (by rw [← ha,h,map_zero])
  obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hn hp
  rw [stollOrd_normalized hp u n r (by rw [← hu,ha])]
  exact Int.natCast_nonneg _
end

variable {k : Type} [Field k] [IsAlgClosed k]
    (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)
local notation "F" => C.left.functionField

theorem stoll_regular_cofinite (hxC : topologicalKrullDim C.left ≤ 1) (a : F) :
    {x : Pts | ¬ ∃ y : stollStalk C x,
      algebraMap (stollStalk C x) F y = a}.Finite := by
  have hloc := LocallyOfFiniteType.isLocallyNoetherian C.hom
  have hcompact := QuasiCompact.compactSpace_of_compactSpace C.hom
  have hnoeth : AlgebraicGeometry.IsNoetherian C.left := ⟨⟩
  have hj := LocallyOfFiniteType.jacobsonSpace C.hom
  obtain ⟨U,hU,s,hs⟩ := C.left.presheaf.exists_germ_eq (x := genericPoint C.left) a
  letI : Nonempty U := ⟨⟨_,hU⟩⟩
  have hi : Topology.IsInducing (pointSupport C) := ⟨rfl⟩
  have closed := stoll_closed_curve (pointSupport C) hi (stoll_support_injective C)
    (stoll_support_range C) hxC
  have ne : pointSupport C ⁻¹' (U : Set C.left)ᶜ ≠ Set.univ := by
    obtain ⟨z,hz,hcl⟩ := nonempty_inter_closedPoints
      (show (U : Set C.left).Nonempty from ⟨_,hU⟩) U.isOpen.isLocallyClosed
    obtain ⟨x,rfl⟩ := exists_point_of_closed C z hcl
    intro h
    have hm : x ∈ pointSupport C ⁻¹' (U : Set C.left)ᶜ := by rw [h]; trivial
    exact hm hz
  apply (closed _ (U.isOpen.isClosed_compl.preimage hi.continuous) ne).subset
  intro x hx hxU
  apply hx
  exact ⟨C.left.presheaf.germ U _ hxU s, (C.left.algebraMap_germ_eq_germToFunctionField hxU s).trans hs⟩

variable [∀ x : (fieldSource k ⟶ C), IsDiscreteValuationRing (stollStalk C x)]
    (hxC : topologicalKrullDim C.left ≤ 1)
    (π : ∀ x : (fieldSource k ⟶ C), stollStalk C x) (irr : ∀ x, Irreducible (π x))

include hxC in
theorem stoll_principal_support (r : Fˣ) :
    (Function.support fun x : Pts => stollOrd (irr x) r).Finite := by
  apply ((stoll_regular_cofinite C hxC r.val).union
    (stoll_regular_cofinite C hxC (r⁻¹).val)).subset
  intro x hx
  by_contra h
  simp only [Set.mem_union,Set.mem_setOf_eq,not_or,not_not] at h
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
  have h₁ := stollOrd_nonneg (irr x) r a ha
  have h₂ := stollOrd_nonneg (irr x) r⁻¹ b hb
  have h₃ := stollOrd_mul (irr x) r r⁻¹
  rw [mul_inv_cancel] at h₃
  have h₄ := stollOrd_mul (irr x) (1 : Fˣ) 1
  rw [one_mul] at h₄
  have hzero : stollOrd (irr x) r = 0 := by omega
  exact hx hzero

def stollPrincipal (hx : topologicalKrullDim C.left ≤ 1)
    (p : ∀ x : (fieldSource k ⟶ C), stollStalk C x) (hp : ∀ x, Irreducible (p x)) (r : Fˣ) : Pts →₀ ℤ :=
  Finsupp.ofSupportFinite _ (stoll_principal_support C hx p hp r)

theorem stollPrincipal_mul (a b : Fˣ) :
    stollPrincipal C hxC π irr (a*b) = stollPrincipal C hxC π irr a + stollPrincipal C hxC π irr b :=
  Finsupp.ext fun x => stollOrd_mul (irr x) a b

theorem stollPrincipal_normalized (x : Pts) (u : (stollStalk C x)ˣ) (n : ℕ) (r : Fˣ)
    (hr : r.val = algebraMap (stollStalk C x) F (u.val * π x ^ n)) :
    stollPrincipal C hxC π irr r x = n :=
  stollOrd_normalized (irr x) u n r hr

end
end Q484.Curve
