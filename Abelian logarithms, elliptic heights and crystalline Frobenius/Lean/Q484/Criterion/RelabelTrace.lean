import Q484.Criterion.TraceApprox

namespace Q484.Criterion

open NumberField

variable {K : Type*} [Field K] {fp : K} {F J J' : Type} [Field F] [NumberField F]
    {q : ℕ} {R : Ideal (RingOfIntegers F) → Subring F}

/-- Pull the original and every sample back through the same list of
output coordinates. Neither the congruence lifts nor the denominator
modules depend on the entry being read. -/
def LocalData.reindex (B : LocalData fp F J q R) (e : J' → J) :
    LocalData fp F J' q R where
  L := B.L
  s := B.s
  samples := B.samples
  ξ := B.ξ
  A := B.A ∘ e
  lift := B.lift
  T := fun v i => B.T v i ∘ e
  c := B.c
  D := B.D
  hden := fun M hm v hv i hi d hd j => B.hden M hm v hv i hi d hd (e j)
  hzero := B.hzero
  hcong := B.hcong
  hres := fun h M hs hm j => B.hres h M hs hm (e j)
  hξ := B.hξ
  hA := fun M hm hs j => B.hA M hm hs (e j)

@[simp] theorem LocalData.reindex_X (B : LocalData fp F J q R) (e : J' → J) (j : J') :
    (B.reindex e).X j = B.X (e j) := rfl

variable [Fintype J] [Fintype J']

@[simp] theorem LocalData.reindex_original (B : LocalData fp F J q R)
    (e : J' → J) (j : J') :
    (B.reindex e).originalVector j = B.originalVector (e j) := rfl

@[simp] theorem LocalData.reindex_sample (B : LocalData fp F J q R)
    (e : J' → J) (v : Ideal (RingOfIntegers F)) (i : B.L) (j : J') :
    (B.reindex e).sampleVector v i j = B.sampleVector v i (e j) := rfl

end Q484.Criterion
