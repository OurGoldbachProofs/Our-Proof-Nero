import Q484.Spectral.TargetKirszbraun

namespace Q484.Tensor
open Q484.Spectral
open scoped Classical

/-- The extension input needs only be stated for a finite subset of the plane. -/
theorem probeFiniteExtension (T : ImageTarget)
    (sep : ∀ a b, T.dist a b ≤ 0 → a = b)
    (ext : ∀ (s : Set (ℝ × ℝ)), s.Finite → ∀ y : ↥s → T.Y,
      (∀ i j, T.dist (y i) (y j) ≤ cartesianLength i.val j.val) →
      ∃ p : ℝ × ℝ → T.Y, (∀ i : ↥s, p i.val = y i) ∧
        ∀ u v, T.dist (p u) (p v) ≤ cartesianLength u v) :
    T.kirszbraun := by
  intro S _ x y short
  let a := fun i : ↥(Set.range x) => Classical.choose i.property
  have ha (i : ↥(Set.range x)) : x (a i) = i.val := Classical.choose_spec i.property
  obtain ⟨p,hp,hs⟩ := ext (Set.range x) (Set.finite_range x) (fun i => y (a i))
    (fun i j => by simpa only [ha] using short (a i) (a j))
  refine ⟨p,funext fun i => ?_,hs⟩
  let z : ↥(Set.range x) := ⟨x i, i, rfl⟩
  refine (hp z).trans (sep _ _ ((short (a z) i).trans ?_))
  rw [ha]
  simp [z,cartesianLength]

end Q484.Tensor
