import Q484.Curve.DiagonalIndependent

namespace Q484.Curve
variable {F R B K : Type*} [Field F] [CommRing R] [CommRing B] [Field K]
    [Algebra F R] [Algebra F K] [Algebra R K] [IsScalarTower F R K]
    [IsDomain R] [IsFractionRing R K] {g : ℕ} {ι : Type*} [Fintype ι]

/-- Tangent test on a sum of copies of a curve. Each component is tested
by a dual-number point over its fixed diagonal point. -/
theorem diagonalDualTangent (res : B →+* R) (t : B) (ht : res t = 0)
    (c r : Fin g → B) (hc : ∀ j, c j = t * r j)
    (x : ι → R →ₐ[F] F)
    (full : ∀ w : Fin g → F, ∃ v : ι → B →+* DualNumber F,
      (∀ i a, (v i a).fst = x i (res a)) ∧ (∀ j, ∑ i, (v i (c j)).snd = w j)) :
    LinearIndependent F (fun j => algebraMap R K (res (r j))) := by
  apply diagonalIndependent (fun j => res (r j)) x
  intro w
  obtain ⟨v,hv,hw⟩ := full w
  refine ⟨fun i => (v i t).snd,?_⟩
  funext j
  refine Eq.trans ?_ (hw j)
  apply Finset.sum_congr rfl
  intro i _
  rw [hc,map_mul]
  change (v i t).snd * x i (res (r j)) =
    (v i t).fst * (v i (r j)).snd + (v i t).snd * (v i (r j)).fst
  rw [hv,hv,ht,map_zero,zero_mul,zero_add]

end Q484.Curve
