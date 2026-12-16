import Q484.Readout.ChartKeep
import Q484.Smooth.RoundIdeal

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Readout
open Q484.Geometry Q484.Smooth

theorem chartGridDen {K L : Type} [Field K] [Field L] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n N : ℕ}
    [NeZero N] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (I : Ideal (𝓞 L)) (hi : I ≠ ⊥)
    (hy : ∀ x (hx : chartKeep C Q label x) j u, IdealClears I
      (sectionValue C.U (C.coord u) (gridBlock Q label x j).toMul.left (hx j))) :
    let J := I * Ideal.span {(N : 𝓞 L)}
    J ≠ ⊥ ∧
    (∀ x, chartKeep C Q label x → IdealClears J ((x.1.val : L) / N)) ∧
    ∀ x (hx : chartKeep C Q label x) j u, IdealClears J
      (sectionValue C.U (C.coord u) (gridBlock Q label x j).toMul.left (hx j)) := by
  have hn : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  refine ⟨mul_ne_zero hi (natCast_span_ne_bot hn),?_,?_⟩
  · intro x _
    apply IdealClears.restrict (D := Ideal.span {(N : 𝓞 L)}) _ Ideal.mul_le_right
    apply idealClears_natCast
    rw [div_eq_mul_inv, mul_comm (N : L), mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), mul_one]
    let S := (integralClosure ℤ L).toSubring
    have h : x.1.val • (1 : L) ∈ S := S.toAddSubgroup.nsmul_mem S.one_mem x.1.val
    rw [nsmul_eq_mul, mul_one] at h
    exact h
  · exact fun x hx j u => (hy x hx j u).restrict Ideal.mul_le_left

end Q484.Readout


