import Q484.Tensor.PlanarWidth

namespace Q484.Perimeter
open Q484.Tensor

private theorem chord_bounds (θ : ℝ) {u v z : ℝ × ℝ} {l r : ℝ}
    (hu : proj θ u ∈ Set.Icc l r) (hv : proj θ v ∈ Set.Icc l r)
    (hz : z ∈ segment ℝ u v) : proj θ z ∈ Set.Icc l r := by
  obtain ⟨c, d, hc, hd, hcd, rfl⟩ := hz
  have he : proj θ (c • u + d • v) = c • proj θ u + d • proj θ v := by
    simp [proj, smul_eq_mul]
    ring
  rw [he]
  exact convex_Icc _ _ hu hv hc hd hcd

theorem chord_projection {S : Set (ℝ × ℝ)} {a b x : ℝ × ℝ} (hf : S.Finite)
    (ha : a ∈ S) (hb : b ∈ S)
    (h : ∀ y ∈ S, ∃ z, z ∈ segment ℝ x y ∧ z ∈ segment ℝ a b) (θ : ℝ) :
    width (insert x S) θ - width S θ =
      width (insert x {a,b}) θ - width {a,b} θ := by
  have hn : S.Nonempty := ⟨a, ha⟩
  have hp : ({a,b} : Set (ℝ × ℝ)).Finite := (Set.finite_singleton b).insert a
  have hpn : ({a,b} : Set (ℝ × ℝ)).Nonempty := Set.insert_nonempty _ _
  have sub : ({a,b} : Set (ℝ × ℝ)) ⊆ S := by
    intro y hy
    rcases Set.mem_insert_iff.mp hy with hya | hyb
    · exact hya.symm ▸ ha
    · exact (Set.mem_singleton_iff.mp hyb).symm ▸ hb
  let L := sInf (proj θ '' {a,b})
  let U := sSup (proj θ '' {a,b})
  have bounds (y) (hy : y ∈ ({a,b} : Set (ℝ × ℝ))) : proj θ y ∈ Set.Icc L U :=
    ⟨csInf_le (hp.image _).bddBelow (Set.mem_image_of_mem _ hy),
      le_csSup (hp.image _).bddAbove (Set.mem_image_of_mem _ hy)⟩
  have small : sInf (proj θ '' S) ≤ L :=
    le_csInf (hpn.image _) fun _ hy =>
      csInf_le (hf.image _).bddBelow (Set.image_mono sub hy)
  have large : U ≤ sSup (proj θ '' S) :=
    csSup_le (hpn.image _) fun _ hy =>
      le_csSup (hf.image _).bddAbove (Set.image_mono sub hy)
  have cross (y) (hy : y ∈ S) :
      min (proj θ x) (proj θ y) ≤ U ∧ L ≤ max (proj θ x) (proj θ y) := by
    obtain ⟨z, hz, hz'⟩ := h y hy
    have h₁ := chord_bounds θ (u := x) (v := y)
      (l := min (proj θ x) (proj θ y)) (r := max (proj θ x) (proj θ y))
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩ hz
    have h₂ := chord_bounds θ (bounds a (by simp)) (bounds b (by simp)) hz'
    exact ⟨h₁.1.trans h₂.2, h₂.1.trans h₁.2⟩
  have top : max (proj θ x) (sSup (proj θ '' S)) - sSup (proj θ '' S) =
      max (proj θ x) U - U := by
    rcases le_or_gt (proj θ x) U with hx | hx
    · rw [max_eq_right (hx.trans large), max_eq_right hx, sub_self, sub_self]
    · have hu : sSup (proj θ '' S) ≤ U := by
        apply csSup_le (hn.image _)
        rintro _ ⟨y, hy, rfl⟩
        exact (min_le_iff.mp (cross y hy).1).resolve_left (not_le.mpr hx)
      rw [le_antisymm hu large]
  have bot : min (proj θ x) (sInf (proj θ '' S)) - sInf (proj θ '' S) =
      min (proj θ x) L - L := by
    rcases le_or_gt L (proj θ x) with hx | hx
    · rw [min_eq_right (small.trans hx), min_eq_right hx, sub_self, sub_self]
    · have hl : L ≤ sInf (proj θ '' S) := by
        apply le_csInf (hn.image _)
        rintro _ ⟨y, hy, rfl⟩
        exact (le_max_iff.mp (cross y hy).2).resolve_left (not_le.mpr hx)
      rw [le_antisymm small hl]
  unfold width
  rw [proj_sup_insert S hf hn, proj_inf_insert S hf hn,
    proj_sup_insert _ hp hpn, proj_inf_insert _ hp hpn]
  dsimp only [U, L] at top bot
  linarith only [top, bot]

end Q484.Perimeter
