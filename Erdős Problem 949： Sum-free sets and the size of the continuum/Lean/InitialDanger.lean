import InitialGood

namespace E949.Ranked
open scoped Classical
noncomputable section
variable {ι α : Type} [Fintype ι] [LinearOrder α] [OrderBot α]

def Mixed (side : ι → Option Bool) (t : ι → ℚ) : Prop :=
  (∃ i, side i = some false ∧ t i ≠ 0) ∧ (∃ j, side j = some true ∧ t j ≠ 0)

structure InitialGeometry (ht : ι → α) (rk : ι → ι → α) (side : ι → Option Bool)
    (A B : Set (ι → ℚ)) (x y : ι → ℚ) (ξ η : ι) : Prop where
  la : ∀ a ∈ A, ∀ i, side i = some true → a i = 0
  rb : ∀ b ∈ B, ∀ i, side i = some false → b i = 0
  lx : ∀ i, side i = some true → x i = 0
  ry : ∀ i, side i = some false → y i = 0
  left : side ξ = some false
  useLeft : x ξ ≠ 0
  right : side η = some true
  useRight : y η ≠ 0
  high : ∀ i, side i ≠ some true → ht i ≤ ht η
  top : ∀ i, y i ≠ 0 → ht i ≤ ht η
  lowRoot : rank ht rk (rootCoords side) < ht ξ
  strong : ∀ b, side b = some true → ∀ i, ht i ≤ rank ht rk {ξ,b}
  closed : ∀ u ∈ offsets side B y, ∀ v ∈ offsets side B y, mid u v ∈ offsets side B y
  symB : ∀ v ∈ B, -v ∈ B

variable {ht : ι → α} {rk : ι → ι → α} {side : ι → Option Bool}
    {A B : Set (ι → ℚ)} {x y : ι → ℚ} {ξ η : ι}

namespace InitialGeometry
variable (g : InitialGeometry ht rk side A B x y ξ η)
include g

theorem right_value {z : ι → ℚ} (hz : z ∈ dyHull (insert x (offsets side B y))) :
    ∀ i, side i = some true → (y+z) i = y i := by
  intro i hi
  have zero := dyHull_vanish (D := offsets side B y) (g.lx i hi)
    (fun _ hu => hu.1 i (by simp [hi])) hz
  rw [Pi.add_apply,zero,add_zero]

theorem mixed_form {t : ι → ℚ} (mem : t ∈ initialSpectrum A B x y side)
    (m : Mixed side t) :
    ∃ z ∈ dyHull (insert x (offsets side B y)), z ξ ≠ 0 ∧ (t = y+z ∨ t = -(y+z)) := by
  rcases mem with (ha|hb)|⟨z,hz,e⟩
  · obtain ⟨i,hi,ne⟩ := m.2
    exact (ne (g.la _ ha i hi)).elim
  · obtain ⟨i,hi,ne⟩ := m.1
    exact (ne (g.rb _ hb i hi)).elim
  refine ⟨z,hz,?_,e⟩
  intro zero
  have off := dyHull_zero (D := offsets side B y) g.useLeft
    (fun _ hu => hu.1 ξ (by simp [g.left])) g.closed hz zero
  obtain ⟨i,hi,ne⟩ := m.1
  apply ne
  rcases e with rfl|rfl
  · exact g.rb _ off.2 i hi
  · exact g.rb _ (g.symB _ off.2) i hi

theorem marked {t : ι → ℚ} (mem : t ∈ initialSpectrum A B x y side)
    (m : Mixed side t) :
    t ξ ≠ 0 ∧ (t η = y η ∨ t η = -y η) ∧ ∀ i, t i ≠ 0 → ht i ≤ ht η := by
  obtain ⟨z,hz,ne,e⟩ := g.mixed_form mem m
  have val := g.right_value hz
  have nonzero : (y+z) ξ ≠ 0 := by rwa [Pi.add_apply,g.ry _ g.left,zero_add]
  have high : ∀ i, (y+z) i ≠ 0 → ht i ≤ ht η := by
    intro i hi
    by_cases h : side i = some true
    · exact g.top i (by rwa [val i h] at hi)
    · exact g.high i h
  rcases e with rfl|rfl
  · exact ⟨nonzero,Or.inl (val η g.right),high⟩
  · exact ⟨by simpa only [Pi.neg_apply,ne_eq,neg_eq_zero] using nonzero,Or.inr (by rw [Pi.neg_apply,val η g.right]),
      fun i hi => high i (by simpa only [Pi.neg_apply,ne_eq,neg_eq_zero] using hi)⟩

theorem not_mixed_right {t : ι → ℚ} (mem : t ∈ initialSpectrum A B x y side)
    (nm : ¬ Mixed side t) (he : t η ≠ 0) : t ∈ B := by
  rcases mem with (ha|hb)|⟨z,hz,e⟩
  · exact (he (g.la _ ha _ g.right)).elim
  · exact hb
  have zero : t ξ = 0 := by
    by_contra hn
    exact nm ⟨⟨ξ,g.left,hn⟩,⟨η,g.right,he⟩⟩
  have off : z ∈ offsets side B y := by
    apply dyHull_zero (D := offsets side B y) g.useLeft
      (fun _ hu => hu.1 ξ (by simp [g.left])) g.closed hz
    rcases e with rfl|rfl <;> simpa [g.ry _ g.left] using zero
  rcases e with rfl|rfl
  · exact off.2
  · exact g.symB _ off.2

theorem nonzero_eta {t : ι → ℚ} (mem : t ∈ initialSpectrum A B x y side)
    (m : Mixed side t) : t η ≠ 0 := by
  rcases (g.marked mem m).2.1 with h|h <;> rw [h] <;> simp [g.useRight]

end InitialGeometry

/-- The marked mass and formulas describe the orientation chosen in Lemma 1.
Only conclusions that are invariant under simultaneous sign reversal enter. -/
structure OrientedPair (ht : ι → α) (rk : ι → ι → α) (S U : Set (ι → ℚ))
    (q d : ι → ℚ) (k : ι) (c : ℚ) : Prop where
  mark : q k ≠ 0
  small : rank ht rk (active U) < ht k
  ne : U.Nonempty
  points : ∀ u ∈ U, q+u ∈ S
  diff : d ∈ S
  pos : 0 < c
  lt : c < 1
  outside : ∀ i ∉ active U, d i = c*q i

namespace OrientedPair
variable {S U : Set (ι → ℚ)} {q d : ι → ℚ} {k : ι} {c : ℚ}
    (h : OrientedPair ht rk S U q d k c)
include h

theorem marked_outside : k ∉ active U := fun hk => h.small.not_ge (ht_le_rank ht rk hk)

theorem diff_ne (i : ι) (hi : i ∉ active U) : d i ≠ 0 ↔ q i ≠ 0 := by
  rw [h.outside i hi,mul_ne_zero_iff]
  exact and_iff_right h.pos.ne'

theorem point_ne (i : ι) (hi : i ∉ active U) {u : ι → ℚ} (hu : u ∈ U) :
    (q+u) i ≠ 0 ↔ q i ≠ 0 := by
  have zero : u i = 0 := by
    by_contra hn
    exact hi (mem_active.mpr ⟨u,hu,hn⟩)
  rw [Pi.add_apply,zero,add_zero]

end OrientedPair
#print axioms InitialGeometry.marked
#print axioms InitialGeometry.not_mixed_right
end
end E949.Ranked

