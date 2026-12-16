import Q484.Signed.SelmerSignedGroup
import Q484.Signed.KummerDualBase

namespace Q484.Signed
noncomputable section

section Strict
variable {N M H : Type*} [Group N] [TopologicalSpace N] [AddCommGroup M]
    [DistribMulAction N M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [AddCommGroup H] (away : AddSubgroup (N → M)) (locInf : (N → M) → H)
    (hloc : ∀ a b, a ∈ signedCocycles N M → b ∈ signedCocycles N M →
      locInf (a + b) = locInf a + locInf b)

def selmerStrictCocycles
    (hadd : ∀ a b, a ∈ signedCocycles N M → b ∈ signedCocycles N M →
      locInf (a + b) = locInf a + locInf b) : AddSubgroup (N → M) where
  carrier := {b | b ∈ signedCocycles N M ∧ b ∈ away ∧ locInf b = 0}
  zero_mem' := by
    have hz := hadd 0 0 (signedCocycles N M).zero_mem (signedCocycles N M).zero_mem
    rw [zero_add] at hz
    exact ⟨(signedCocycles N M).zero_mem,away.zero_mem,
      add_left_cancel (hz.symm.trans (add_zero _).symm)⟩
  add_mem' := by
    rintro a b ⟨ha,aa,za⟩ ⟨hb,ab,zb⟩
    exact ⟨(signedCocycles N M).add_mem ha hb,away.add_mem aa ab,by
      rw [hadd a b ha hb,za,zb,zero_add]⟩
  neg_mem' := by
    rintro a ⟨ha,aa,za⟩
    have hn := (signedCocycles N M).neg_mem ha
    refine ⟨hn,away.neg_mem aa,?_⟩
    have hz := hadd 0 0 (signedCocycles N M).zero_mem (signedCocycles N M).zero_mem
    rw [zero_add] at hz
    have h0 : locInf 0 = 0 := add_left_cancel (hz.symm.trans (add_zero _).symm)
    have eq := hadd a (-a) ha hn
    rw [add_neg_cancel,h0,za,zero_add] at eq
    exact eq.symm

def selmerStrictGroup
    (hadd : ∀ a b, a ∈ signedCocycles N M → b ∈ signedCocycles N M →
      locInf (a + b) = locInf a + locInf b) :
    AddSubgroup ((N → M) ⧸ (signedCoboundary N M).range) :=
  (selmerStrictCocycles away locInf hadd).map
    (QuotientAddGroup.mk' (signedCoboundary N M).range)

theorem selmerStrictGroup_iff [ContinuousSMul N M]
    (ha : (signedCoboundary N M).range ≤ away)
    (hz : ∀ m, locInf (signedCoboundary N M m) = 0) (b : N → M) :
    QuotientAddGroup.mk b ∈ selmerStrictGroup away locInf hloc ↔
      b ∈ signedCocycles N M ∧ b ∈ away ∧ locInf b = 0 := by
  have h : (signedCoboundary N M).range ≤ selmerStrictCocycles away locInf hloc := by
    rintro _ ⟨m,rfl⟩
    exact ⟨signedCoboundary_le_cocycles N M ⟨m,rfl⟩,ha ⟨m,rfl⟩,hz m⟩
  exact signed_mk_mem_map_iff _ h b

variable {J : Type*} [AddCommGroup J] {p : ℕ} [Fact p.Prime]
    [Module (PowerSeries ℤ_[p]) J] (tate : J →+ H →+ AddCircle (1 : ℚ))
    (col : J →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])

theorem selmerStrict_le :
    selmerStrictGroup away locInf hloc ≤ selmerSignedGroup away locInf tate col hloc := by
  rintro _ ⟨b,⟨hb,ab,zb⟩,rfl⟩
  exact ⟨b,⟨hb,ab,fun j => by rw [zb,map_zero]⟩,rfl⟩

def selmerStrictInclusion :
    selmerStrictGroup away locInf hloc →+ selmerSignedGroup away locInf tate col hloc :=
  AddSubgroup.inclusion (selmerStrict_le away locInf hloc tate col)

end Strict

variable (R : Type*) [CommRing R] {A : Type*} [AddCommGroup A]
    (S B : AddSubgroup A) (h : S ≤ B)
    [Module R (KummerChar S)] [Module R (KummerChar B)]
    (hsmul : ∀ (r : R) (χ : KummerChar B) (x : S),
      (r • χ) (AddSubgroup.inclusion h x) = (r • kummerPull (AddSubgroup.inclusion h) χ) x)

def selmerStrictRestrict
    (he : ∀ (r : R) (χ : KummerChar B) (x : S),
      (r • χ) (AddSubgroup.inclusion h x) = (r • kummerPull (AddSubgroup.inclusion h) χ) x) :
    KummerChar B →ₗ[R] KummerChar S where
  toFun := kummerPull (AddSubgroup.inclusion h)
  map_add' := map_add (kummerPull (AddSubgroup.inclusion h))
  map_smul' r χ := AddMonoidHom.ext (he r χ)

theorem selmerStrictRestrict_surjective :
    Function.Surjective (selmerStrictRestrict R S B h hsmul) := by
  have hi : Function.Injective (AddSubgroup.inclusion h) := by
    intro x y hxy
    exact Subtype.ext (congrArg (fun b : B => b.val) hxy)
  exact CharacterModule.dual_surjective_of_injective (AddSubgroup.inclusion h).toIntLinearMap hi

end
end Q484.Signed
