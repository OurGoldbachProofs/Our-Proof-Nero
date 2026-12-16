import Q484.Curve.AlgebraicPart

namespace Q484.Curve
open Module MvPolynomial

variable {k K ρ σ ι A I : Type*} [Field k] [Infinite k] [Field K] [Algebra k K]
  [Fintype ρ] [Fintype ι] [AddCommGroup A]

/-- Maximize the dimension of the Lie algebra among subvarieties whose
tangent vectors lie in all maximal column spaces. The argument uses
finite-dimensionality even when the family of subvarieties is infinite. -/
theorem maximal_lie_subgroup
    (M : Matrix ρ ι (MvPolynomial σ k)) {x : σ → K} (hx : AlgebraicIndependent k x)
    (Γ : AddSubgroup A) (L : A →+ (ρ → K))
    (spans : columnsAt M x = Submodule.span K (L '' (Γ : Set A)))
    (points : I → AddSubgroup A) (lie : I → Submodule k (ρ → k))
    (origin : ∃ i, lie i = ⊥)
    (add : ∀ i j, ∃ s, lie s = lie i ⊔ lie j)
    (faithful : ∀ i j, lie i ≤ lie j → points i ≤ points j)
    (tangent : ∀ i a, a ∈ points i →
      L a ∈ Submodule.span K ((fun v : ρ → k => algebraMap k K ∘ v) '' (lie i : Set (ρ → k)))) :
    ∃ h : I, (∀ v ∈ lie h, algebraMap k K ∘ v ∈ columnsAt M x) ∧
      (points h : Set A) ⊆ logPreimage Γ L K ∧
      ∀ i, (∀ v ∈ lie i, ∀ y : σ → k, finrank k (columnsAt M y) =
        finrank K (columnsAt M x) → v ∈ columnsAt M y) →
        lie i ≤ lie h ∧ points i ≤ points h := by
  classical
  let V := ⨅ y : σ → k, ⨅ (_ : finrank k (columnsAt M y) = finrank K (columnsAt M x)),
    columnsAt M y
  have ex : ∃ n : ℕ, ∃ i, lie i ≤ V ∧ finrank k (ρ → k) - finrank k (lie i) = n := by
    obtain ⟨i,hi⟩ := origin
    exact ⟨_,i,by rw [hi]; exact bot_le,rfl⟩
  obtain ⟨h,hh,dh⟩ := Nat.find_spec ex
  have alg (v) (hv : v ∈ lie h) : algebraMap k K ∘ v ∈ columnsAt M x := by
    apply (algebraic_part_test M hx v).mpr
    simpa only [V, Submodule.mem_iInf] using hh hv
  refine ⟨h,alg,?_,?_⟩
  · intro a ha
    change L a ∈ Submodule.span K (L '' (Γ : Set A))
    rw [← spans]
    refine (Submodule.span_le.mpr ?_) (tangent h a ha)
    rintro _ ⟨v,hv,rfl⟩
    exact alg _ hv
  · intro i hi
    have inc : lie i ≤ V := by
      intro v hv
      simpa only [V, Submodule.mem_iInf] using hi v hv
    obtain ⟨s,hs⟩ := add h i
    have hsV : lie s ≤ V := hs.le.trans (sup_le hh inc)
    have d := Nat.find_min' ex (show ∃ j, lie j ≤ V ∧
      finrank k (ρ → k) - finrank k (lie j) = finrank k (ρ → k) - finrank k (lie s)
      from ⟨s,hsV,rfl⟩)
    have ble : finrank k (lie s) ≤ finrank k (ρ → k) := Submodule.finrank_le _
    have eq := Submodule.eq_of_le_of_finrank_le
      (show lie h ≤ lie s from le_sup_left.trans hs.ge) (by omega)
    have le : lie i ≤ lie h := (show lie i ≤ lie s from le_sup_right.trans hs.ge).trans eq.ge
    exact ⟨le,faithful i h le⟩

end Q484.Curve
