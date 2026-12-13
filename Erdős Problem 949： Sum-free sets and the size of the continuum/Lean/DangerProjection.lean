import DangerReplacement
namespace E949.Ranked
open scoped Classical
noncomputable section
variable {ι α : Type} [Fintype ι] [LinearOrder α] [OrderBot α]
    {ht : ι → α} {rk : ι → ι → α} {side : ι → Option Bool}
    {A B U : Set (ι → ℚ)} {x y q d : ι → ℚ} {ξ η k : ι} {c : ℚ}

namespace InitialGeometry
variable (g : InitialGeometry ht rk side A B x y ξ η)
    (h : OrientedPair ht rk (initialSpectrum A B x y side) U q d k c)
include g h

theorem right_multiple
    (mix : Mixed side d ∨ ∃ u ∈ U, Mixed side (q+u)) :
    ∃ b : ℚ, b ≠ 0 ∧ ∀ i, side i = some true → q i = b*y i := by
  rcases g.dichotomy h mix with ⟨_,hp|hp⟩|⟨md,_⟩
  · obtain ⟨u,hu⟩ := h.ne
    obtain ⟨z,hz,e⟩ := hp _ hu
    refine ⟨1,one_ne_zero,fun i hi => ?_⟩
    rw [← g.right_offsets h mix hu i hi,e,g.right_value hz i hi,one_mul]
  · obtain ⟨u,hu⟩ := h.ne
    obtain ⟨z,hz,e⟩ := hp _ hu
    refine ⟨-1,neg_ne_zero.mpr one_ne_zero,fun i hi => ?_⟩
    rw [← g.right_offsets h mix hu i hi,e,Pi.neg_apply,g.right_value hz i hi,neg_one_mul]
  · have out : ∀ i, side i = some true → c*q i = d i :=
      fun i hi => (h.outside i ((g.location h mix).2.2.1 i hi)).symm
    obtain ⟨z,hz,_,e|e⟩ := g.mixed_form h.diff md
    · refine ⟨c⁻¹,inv_ne_zero h.pos.ne',fun i hi => ?_⟩
      apply mul_left_cancel₀ h.pos.ne'
      rw [out i hi,e,g.right_value hz i hi,← mul_assoc,mul_inv_cancel₀ h.pos.ne',one_mul]
    · refine ⟨-c⁻¹,neg_ne_zero.mpr (inv_ne_zero h.pos.ne'),fun i hi => ?_⟩
      apply mul_left_cancel₀ h.pos.ne'
      rw [out i hi,e,Pi.neg_apply,g.right_value hz i hi,← mul_assoc,mul_neg,
        mul_inv_cancel₀ h.pos.ne',neg_one_mul]

theorem mixed_projections [Fintype U] {γ : U → ℚ}
    (formula : ∀ i, d i = 2*c*q i + ∑ u, γ u * (q+u.val) i)
    (mix : Mixed side d ∨ ∃ u ∈ U, Mixed side (q+u)) (m : Mixed side q) :
    (∃ a : ℚ, a ≠ 0 ∧ ∀ i, side i = some false → q i = a*x i) ∧
    (∃ b : ℚ, b ≠ 0 ∧ ∀ i, side i = some true → q i = b*y i) ∧
    (∀ u ∈ U, ∃ b : ℚ, ∀ i, side i = some false → u i = b*x i) ∧
    (∀ i, side i = some false → x i ≠ 0 → i ∈ active U) := by
  obtain ⟨⟨a,ha⟩,span,activeX⟩ := g.projected h formula mix
  refine ⟨⟨a,?_,ha⟩,g.right_multiple h mix,span,activeX⟩
  obtain ⟨i,hi,ne⟩ := m.1
  intro eq
  exact ne (by rw [ha i hi,eq,zero_mul])

#print axioms mixed_projections
end InitialGeometry
end
end E949.Ranked

