import Q484.Crystal.SliceDifferential
import Q484.Crystal.SliceHigh
import Q484.Crystal.SliceLiftMatrix
import Q484.Crystal.SliceInverse

namespace Q484.Crystal
open IsLocalRing

theorem slice_normalize {A : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] (W T : WeierstrassCurve A) (l : Fin 5)
    (he : W.map (residue A) = T.map (residue A))
    (ht : ∀ w : Fin 4 → ResidueField A,
      (∀ i : Fin 5, i ≠ l → sliceTangent (T.map (residue A)) w i = 0) → w = 0) :
    ∃! v : Fin 5 → A, (∀ i, v i ∈ maximalIdeal A) ∧
      ∃ hu : IsUnit (1 + v 0), sliceChange v hu • W = sliceShift T l (v 4) := by
  let I := maximalIdeal A
  obtain ⟨L,hL⟩ := slice_lift_matrix W T l he ht
  have linear : ∀ n : ℕ, 0 < n → ∀ x y : Fin 5 → A,
      (∀ i, x i ∈ I) → (∀ i, y i ∈ I) → (∀ i, x i - y i ∈ I^n) →
      ∀ i, sliceEquations W T l x i - sliceEquations W T l y i - L (x-y) i ∈ I^(n+1) := by
    intro n hn x y hx hy hxy i
    rw [hL]
    fin_cases i
    · exact sliceDifferential_zero I W T l n hn x y hx hy hxy
    · exact sliceDifferential_one I W T l n hn x y hx hy hxy
    · exact sliceDifferential_two I W T l n hn x y hx hy hxy
    · exact sliceDifferential_three I W T l n hn x y hx hy hxy
    · exact sliceDifferential_four I W T l n hn x y hx hy hxy
  have hy (i : Fin 5) : (0 : Fin 5 → A) i - sliceEquations W T l 0 i ∈ I := by
    have h₁ : residue A W.a₁ = residue A T.a₁ := congrArg WeierstrassCurve.a₁ he
    have h₂ : residue A W.a₂ = residue A T.a₂ := congrArg WeierstrassCurve.a₂ he
    have h₃ : residue A W.a₃ = residue A T.a₃ := congrArg WeierstrassCurve.a₃ he
    have h₄ : residue A W.a₄ = residue A T.a₄ := congrArg WeierstrassCurve.a₄ he
    have h₆ : residue A W.a₆ = residue A T.a₆ := congrArg WeierstrassCurve.a₆ he
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change residue A _ = 0
    fin_cases i <;> simp [sliceEquations,h₁,h₂,h₃,h₄,h₆]
  obtain ⟨v,hv,uniq⟩ := slice_inverse I (sliceEquations W T l) L linear 0 hy
  have h0 : residue A (v 0) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hv.1 0)
  have hu : IsUnit (1 + v 0) := (residue_ne_zero_iff_isUnit _).mp (by
    rw [map_add,map_one,h0,add_zero]; exact one_ne_zero)
  refine ⟨v,⟨hv.1,hu,(sliceEquations_iff W T l v hu).mp (fun i => congrFun hv.2 i)⟩,?_⟩
  rintro w ⟨hw,hw0,hw'⟩
  exact uniq w ⟨hw,funext ((sliceEquations_iff W T l w hw0).mpr hw')⟩

end Q484.Crystal
