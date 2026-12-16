import Q484.Signed.SelmerStrict

namespace Q484.Signed
noncomputable section

variable {N M H : Type*} [Group N] [TopologicalSpace N] [AddCommGroup M]
    [DistribMulAction N M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [AddCommGroup H] (away : AddSubgroup (N → M)) (locInf : (N → M) → H)
    (hloc : ∀ a b, a ∈ signedCocycles N M → b ∈ signedCocycles N M →
      locInf (a + b) = locInf a + locInf b)
    {J : Type*} [AddCommGroup J] {p : ℕ} [Fact p.Prime]
    [Module (PowerSeries ℤ_[p]) J] (tate : J →+ H →+ AddCircle (1 : ℚ))
    (col : J →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (hz : ∀ m, locInf (signedCoboundary N M m) = 0)

include hz in
private theorem strictLocExists :
    ∃ f : selmerSignedGroup away locInf tate col hloc →+ H,
      ∀ (x : selmerSignedGroup away locInf tate col hloc) (b : N → M), b ∈ signedCocycles N M → QuotientAddGroup.mk b = x.val → f x = locInf b := by
  have reps (x : selmerSignedGroup away locInf tate col hloc) :
      ∃ b, b ∈ signedCocycles N M ∧ QuotientAddGroup.mk b = x.val := by
    obtain ⟨b,hb,he⟩ := x.property
    exact ⟨b,hb.1,he⟩
  choose rep hr he using reps
  have ev (x : selmerSignedGroup away locInf tate col hloc) (b : N → M)
      (hb : b ∈ signedCocycles N M) (eq : QuotientAddGroup.mk b = x.val) :
      locInf (rep x) = locInf b := by
    have h : QuotientAddGroup.mk (rep x - b) =
        (0 : (N → M) ⧸ (signedCoboundary N M).range) := by
      change QuotientAddGroup.mk (rep x) - QuotientAddGroup.mk b =
        (0 : (N → M) ⧸ (signedCoboundary N M).range)
      rw [he,eq,sub_self]
    obtain ⟨m,hm⟩ := (QuotientAddGroup.eq_zero_iff _).mp h
    have h0 : locInf (rep x - b) = 0 := hm ▸ hz m
    have e := hloc (rep x - b) b ((signedCocycles N M).sub_mem (hr x) hb) hb
    rwa [sub_add_cancel,h0,zero_add] at e
  refine ⟨{ toFun := fun x => locInf (rep x),map_zero' := ?_,map_add' := ?_ },ev⟩
  · refine (ev 0 0 (signedCocycles N M).zero_mem rfl).trans ?_
    simpa only [map_zero] using hz 0
  · intro x y
    refine (ev (x+y) (rep x + rep y) ((signedCocycles N M).add_mem (hr x) (hr y)) ?_).trans
      (hloc _ _ (hr x) (hr y))
    change QuotientAddGroup.mk (rep x) + QuotientAddGroup.mk (rep y) = x.val + y.val
    rw [he,he]

def selmerStrictLoc (hzero : ∀ m, locInf (signedCoboundary N M m) = 0) :
    selmerSignedGroup away locInf tate col hloc →+ H :=
  (strictLocExists away locInf hloc tate col hzero).choose

theorem selmerStrictLoc_apply (x : selmerSignedGroup away locInf tate col hloc)
    (b : N → M) (hb : b ∈ signedCocycles N M) (he : QuotientAddGroup.mk b = x.val) :
    selmerStrictLoc away locInf hloc tate col hz x = locInf b :=
  (strictLocExists away locInf hloc tate col hz).choose_spec x b hb he

theorem selmerStrictExact : Function.Exact (selmerStrictInclusion away locInf hloc tate col)
    (selmerStrictLoc away locInf hloc tate col hz) := by
  intro x
  constructor
  · intro hx
    obtain ⟨b,hb,he⟩ := x.property
    have h0 := (selmerStrictLoc_apply away locInf hloc tate col hz x b hb.1 he).symm.trans hx
    exact ⟨⟨x.val,⟨b,⟨hb.1,hb.2.1,h0⟩,he⟩⟩,Subtype.ext rfl⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨b,hb,he⟩ := y.property
    exact (selmerStrictLoc_apply away locInf hloc tate col hz (selmerStrictInclusion away locInf hloc tate col y) b hb.1 he).trans hb.2.2

end
end Q484.Signed
