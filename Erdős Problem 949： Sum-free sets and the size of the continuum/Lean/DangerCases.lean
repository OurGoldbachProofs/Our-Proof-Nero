import DangerLocation
namespace E949.Ranked
open scoped Classical
noncomputable section
variable {ι α : Type} [Fintype ι] [LinearOrder α] [OrderBot α]
    {ht : ι → α} {rk : ι → ι → α} {side : ι → Option Bool}
    {A B U : Set (ι → ℚ)} {x y q d : ι → ℚ} {ξ η k : ι} {c : ℚ}

namespace InitialGeometry
variable (g : InitialGeometry ht rk side A B x y ξ η)
    (h : OrientedPair ht rk (initialSpectrum A B x y side) U q d k c)
include g


theorem positive {v : ι → ℚ} (mem : v ∈ initialSpectrum A B x y side)
    (agree : ∀ i, side i = some true → v i = y i) :
    ∃ z ∈ dyHull (insert x (offsets side B y)), v = y+z := by
  by_cases m : Mixed side v
  · obtain ⟨z,hz,_,e|e⟩ := g.mixed_form mem m
    · exact ⟨z,hz,e⟩
    · have he := agree η g.right
      rw [e,Pi.neg_apply,g.right_value hz η g.right] at he
      exact (g.useRight (by linarith)).elim
  have hb := g.not_mixed_right mem m (by rw [agree η g.right]; exact g.useRight)
  have off : v-y ∈ offsets side B y := by
    constructor
    · intro i hi
      rw [Pi.sub_apply]
      cases e : side i with
      | none => exact (hi e).elim
      | some b =>
        cases b with
        | false => rw [g.rb _ hb i e,g.ry i e,sub_self]
        | true => exact sub_eq_zero.mpr (agree _ e)
    · rwa [show y+(v-y) = v by abel]
  exact ⟨v-y,dyHull_mix.mpr ⟨0,Mix.offset off⟩,by abel⟩

theorem negative {v : ι → ℚ} (mem : v ∈ initialSpectrum A B x y side)
    (agree : ∀ i, side i = some true → v i = -y i) :
    ∃ z ∈ dyHull (insert x (offsets side B y)), v = -(y+z) := by
  have neg : -v ∈ initialSpectrum A B x y side := by
    rcases mem with (ha|hb)|⟨z,hz,e|e⟩
    · have he := agree η g.right
      rw [g.la _ ha η g.right] at he
      exact (g.useRight (neg_eq_zero.mp he.symm)).elim
    · exact Or.inl (Or.inr (g.symB _ hb))
    · exact Or.inr ⟨z,hz,Or.inr (congrArg Neg.neg e)⟩
    · exact Or.inr ⟨z,hz,Or.inl (by rw [e,neg_neg])⟩
  obtain ⟨z,hz,e⟩ := g.positive neg (by
    intro i hi
    rw [Pi.neg_apply,agree i hi,neg_neg])
  exact ⟨z,hz,by rw [← e,neg_neg]⟩

theorem left_multiple {v : ι → ℚ} (mem : v ∈ initialSpectrum A B x y side)
    (he : v η ≠ 0) :
    ∃ a : ℚ, ∀ i, side i = some false → v i = a*x i := by
  by_cases m : Mixed side v
  · obtain ⟨z,hz,_,e⟩ := g.mixed_form mem m
    obtain ⟨a,ha⟩ := dyHull_mix.mp hz
    have zval : ∀ i, side i = some false → z i = a*x i := by
      intro i hi
      exact ha.outside i (fun _ hu => hu.1 i (by simp [hi]))
    rcases e with e|e
    · refine ⟨a,fun i hi => ?_⟩
      rw [e,Pi.add_apply,g.ry i hi,zero_add,zval i hi]
    · refine ⟨-a,fun i hi => ?_⟩
      rw [e,Pi.neg_apply,Pi.add_apply,g.ry i hi,zero_add,zval i hi,neg_mul]
  · exact ⟨0,fun i hi => by rw [g.rb _ (g.not_mixed_right mem m he) i hi,zero_mul]⟩

include h

theorem right_offsets (mix : Mixed side d ∨ ∃ u ∈ U, Mixed side (q+u))
    {u : ι → ℚ} (hu : u ∈ U) (i : ι) (hi : side i = some true) :
    (q+u) i = q i := by
  have vanish : u i = 0 := by
    by_contra ne
    exact (g.location h mix).2.2.1 i hi (mem_active.mpr ⟨u,hu,ne⟩)
  rw [Pi.add_apply,vanish,add_zero]

theorem dichotomy (mix : Mixed side d ∨ ∃ u ∈ U, Mixed side (q+u)) :
    (d ∈ B ∧
      ((∀ u ∈ U, ∃ z ∈ dyHull (insert x (offsets side B y)), q+u = y+z) ∨
       (∀ u ∈ U, ∃ z ∈ dyHull (insert x (offsets side B y)), q+u = -(y+z)))) ∨
    (Mixed side d ∧ ∀ u ∈ U, q+u ∈ B) := by
  obtain ⟨off,ne⟩ := g.eta_propagates h mix
  by_cases md : Mixed side d
  · right
    refine ⟨md,?_⟩
    intro u hu
    exact g.not_mixed_right (h.points u hu) (g.not_both h hu md)
      ((h.point_ne η off hu).mpr ne)
  left
  refine ⟨g.not_mixed_right h.diff md ((h.diff_ne η off).mpr ne),?_⟩
  obtain ⟨v,hv,mv⟩ := mix.resolve_left md
  obtain ⟨z,hz,_,e⟩ := g.mixed_form (h.points v hv) mv
  rcases e with e|e
  · left
    intro u hu
    apply g.positive (h.points u hu)
    intro i hi
    rw [g.right_offsets h mix hu i hi,← g.right_offsets h mix hv i hi,e,g.right_value hz i hi]
  · right
    intro u hu
    apply g.negative (h.points u hu)
    intro i hi
    rw [g.right_offsets h mix hu i hi,← g.right_offsets h mix hv i hi,e,Pi.neg_apply,g.right_value hz i hi]

#print axioms left_multiple
#print axioms dichotomy
end InitialGeometry
end
end E949.Ranked

