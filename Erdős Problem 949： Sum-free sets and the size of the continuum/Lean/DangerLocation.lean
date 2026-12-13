import InitialDanger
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


theorem eta_propagates (mix : Mixed side d ∨ ∃ u ∈ U, Mixed side (q+u)) :
    η ∉ active U ∧ q η ≠ 0 := by
  have ktop : ht k ≤ ht η := by
    rcases mix with m|⟨u,hu,m⟩
    · exact (g.marked h.diff m).2.2 k ((h.diff_ne k h.marked_outside).mpr h.mark)
    · exact (g.marked (h.points u hu) m).2.2 k ((h.point_ne k h.marked_outside hu).mpr h.mark)
  have outside : η ∉ active U := fun hi =>
    h.small.not_ge (ktop.trans (ht_le_rank ht rk hi))
  refine ⟨outside,?_⟩
  rcases mix with m|⟨u,hu,m⟩
  · exact (h.diff_ne η outside).mp (g.nonzero_eta h.diff m)
  · exact (h.point_ne η outside hu).mp (g.nonzero_eta (h.points u hu) m)

theorem not_both {u : ι → ℚ} (hu : u ∈ U) (md : Mixed side d)
    (mu : Mixed side (q+u)) : False := by
  have outside := (g.eta_propagates h (Or.inl md)).1
  have zero : u η = 0 := by
    by_contra hn
    exact outside (mem_active.mpr ⟨u,hu,hn⟩)
  have hu' := (g.marked (h.points u hu) mu).2.1
  rw [Pi.add_apply,zero,add_zero] at hu'
  have hd := (g.marked h.diff md).2.1
  rw [h.outside η outside] at hd
  have ne : c * y η ≠ y η := by
    intro e
    exact h.lt.ne (mul_right_cancel₀ g.useRight (e.trans (one_mul _).symm))
  have opp : c * y η ≠ -y η := by
    intro e
    have he : c = -1 := mul_right_cancel₀ g.useRight (e.trans (neg_one_mul _).symm)
    linarith [h.pos]
  rcases hu' with e|e <;> rw [e] at hd
  · exact hd.elim ne opp
  · rw [mul_neg] at hd
    exact hd.elim (fun v => opp (neg_eq_iff_eq_neg.mp v))
      (fun v => ne (neg_injective v))

theorem location (mix : Mixed side d ∨ ∃ u ∈ U, Mixed side (q+u)) :
    ξ ∈ active U ∧ side k = some true ∧
    (∀ j, side j = some true → j ∉ active U) ∧
    ht ξ ≤ rank ht rk (active U) ∧ q η ≠ 0 := by
  obtain ⟨o,ne⟩ := g.eta_propagates h mix
  have not_left : ∀ i, i ∉ active U → q i ≠ 0 → side i ≠ some false := by
    intro i ho hn he
    obtain ⟨u,hu⟩ := h.ne
    exact g.not_both h hu
      ⟨⟨i,he,(h.diff_ne i ho).mpr hn⟩,⟨η,g.right,(h.diff_ne η o).mpr ne⟩⟩
      ⟨⟨i,he,(h.point_ne i ho hu).mpr hn⟩,⟨η,g.right,(h.point_ne η o hu).mpr ne⟩⟩
  have activeξ : ξ ∈ active U := by
    by_contra ho
    refine not_left ξ ho ?_ g.left
    rcases mix with md|⟨u,hu,mu⟩
    · exact (h.diff_ne ξ ho).mp (g.marked h.diff md).1
    · exact (h.point_ne ξ ho hu).mp (g.marked (h.points u hu) mu).1
  have lower := ht_le_rank ht rk activeξ
  have onR : side k = some true := by
    cases e : side k with
    | none =>
      have kr : k ∈ rootCoords side := Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩
      exact (h.small.not_ge (((ht_le_rank ht rk kr).trans g.lowRoot.le).trans lower)).elim
    | some b =>
      cases b with
      | false => exact (not_left k h.marked_outside h.mark e).elim
      | true => rfl
  refine ⟨activeξ,onR,?_,lower,ne⟩
  intro j hj hj'
  apply h.small.not_ge
  refine (g.strong j hj k).trans (rank_mono ht rk ?_)
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact activeξ
  · exact hj'

#print axioms location
end InitialGeometry
end
end E949.Ranked

