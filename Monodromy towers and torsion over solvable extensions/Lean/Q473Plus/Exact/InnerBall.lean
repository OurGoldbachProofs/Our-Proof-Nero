import Q473Plus.Exact.Lattice

namespace Q473Plus.Exact
open Matrix
variable {p : ℕ} [Fact p.Prime] {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace X] [CompactSpace X]

theorem uniformDeterminant
    (f : X → X → ℤ_[p]) (cont : ∀ x, Continuous (f x))
    (nonzero : ∀ x, f x x ≠ 0) :
    ∃ c : ℕ, ∀ y, ∃ x, f x y ∣ (p : ℤ_[p]) ^ c := by
  classical
  let U := fun x => {y | ‖f x y - f x x‖ < ‖f x x‖}
  have op (x : X) : IsOpen (U x) :=
    isOpen_lt (((cont x).sub continuous_const).norm) continuous_const
  have self (x : X) : x ∈ U x := by
    simpa [U] using (norm_pos_iff.mpr (nonzero x))
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U op
    (fun x _ => Set.mem_iUnion.mpr ⟨x,self x⟩)
  refine ⟨t.sup (fun x => (f x x).valuation),?_⟩
  intro y
  obtain ⟨x,hx,hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
  have he : ‖f x y‖ = ‖f x x‖ := by
    have h : ‖f x y + -f x x‖ < ‖-f x x‖ := by
      rw [norm_neg, ← sub_eq_add_neg]
      exact hy
    simpa only [norm_neg] using PadicInt.norm_eq_of_norm_add_lt_right h
  have hn := norm_pos_iff.mp (he.symm ▸ norm_pos_iff.mpr (nonzero x) : 0 < ‖f x y‖)
  have hv : (f x y).valuation ≤ (f x x).valuation := by
    apply (PadicInt.norm_le_pow_iff_le_valuation _ (nonzero x) _).mp
    rw [← he, PadicInt.norm_eq_zpow_neg_valuation hn]
  refine ⟨x,?_⟩
  have hdiv : f x y ∣ (p : ℤ_[p]) ^ (f x y).valuation := by
    nth_rewrite 1 [PadicInt.unitCoeff_spec hn]
    simp
  exact hdiv.trans (pow_dvd_pow _ (hv.trans (Finset.le_sup (f := fun x => (f x x).valuation) hx)))

theorem innerBall
    (A : X → X → Matrix ι ι ℤ_[p])
    (cont : ∀ x, Continuous fun y => (A x y).det)
    (basis : ∀ x, (A x x).det ≠ 0) :
    ∃ c : ℕ, ∀ y (L : Submodule ℤ_[p] (ι → ℤ_[p])),
      (∀ x v, A x y *ᵥ v ∈ L) → ∀ z : ι → ℤ_[p], (p : ℤ_[p]) ^ c • z ∈ L := by
  obtain ⟨c,hc⟩ := uniformDeterminant (fun x y => (A x y).det) cont basis
  refine ⟨c,?_⟩
  intro y L inc z
  obtain ⟨x,u,hu⟩ := hc y
  have h := inc x ((A x y).adjugate *ᵥ (u • z))
  rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul, ← hu] at h
  exact h

theorem finiteFromConjugates
    (A : X → X → Matrix ι ι ℤ_[p])
    (cont : ∀ x, Continuous fun y => (A x y).det)
    (basis : ∀ x, (A x x).det ≠ 0) :
    Finite {L : Submodule ℤ_[p] (ι → ℤ_[p]) // ∃ y, ∀ x v, A x y *ᵥ v ∈ L} := by
  obtain ⟨c,hc⟩ := innerBall A cont basis
  letI := normalizedLattices_finite p ι c
  let embed : {L : Submodule ℤ_[p] (ι → ℤ_[p]) // ∃ y, ∀ x v, A x y *ᵥ v ∈ L} →
      {L : Submodule ℤ_[p] (ι → ℤ_[p]) // ∀ z : ι → ℤ_[p], (p : ℤ_[p]) ^ c • z ∈ L} :=
    fun L => ⟨L.val,by obtain ⟨y,h⟩ := L.property; exact hc y _ h⟩
  refine Finite.of_injective embed ?_
  intro L M h
  have eq := congrArg Subtype.val h
  exact Subtype.ext eq

end Q473Plus.Exact
