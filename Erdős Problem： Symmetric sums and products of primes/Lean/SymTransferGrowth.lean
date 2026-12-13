import Mathlib

open Filter
namespace SymTransfer

theorem growth {F : ℤ → ℝ} {G : Set ℤ} {N : ℕ} {M : ℝ}
    (sub : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.cofinite, |F n| ≤ ε * |(n : ℝ)|)
    (step : ∀ y ∈ G, N ≤ y.natAbs → ∃ u ∈ G, ∃ v ∈ G,
      y.natAbs < u.natAbs ∧ y.natAbs < v.natAbs ∧
      u.natAbs + v.natAbs = 4 * y.natAbs ∧ (F u + F v) / 4 - 2 * M ≤ F y) :
    BddBelow (F '' G) := by
  have bound (x : ℤ) (hx : x ∈ G) (hN : N ≤ x.natAbs) : -4 * |M| ≤ F x := by
    by_contra! bad
    let ε : ℝ := (-4 * |M| - F x) / (x.natAbs + 1 : ℝ)
    have pos : 0 < ε := div_pos (by linarith) (by positivity)
    have eq : ε * ((x.natAbs : ℝ) + 1) = -4 * |M| - F x := div_mul_cancel₀ _ (by positivity)
    let S := {y : ℤ | y ∈ G ∧ N ≤ y.natAbs ∧ F y + ε * y.natAbs < -4 * |M|}
    have fin : S.Finite := by
      have exc : {n : ℤ | |F n| ≤ ε * |(n : ℝ)|}ᶜ.Finite := sub ε pos
      apply exc.subset
      rintro y ⟨_,_,hy⟩ h
      change |F y| ≤ ε * |(y : ℝ)| at h
      have a : (y.natAbs : ℝ) = |(y : ℝ)| := by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [← a] at h
      linarith [neg_le_abs (F y),abs_nonneg M]
    have ne : S.Nonempty := ⟨x,hx,hN,by linarith⟩
    obtain ⟨y,hy',maximal⟩ := fin.toFinset.exists_max_image Int.natAbs
      (by simpa using ne : fin.toFinset.Nonempty)
    obtain ⟨hy,n,b⟩ := fin.mem_toFinset.mp hy'
    have lower (u : ℤ) (hu : u ∈ G) (gt : y.natAbs < u.natAbs) :
        -4 * |M| ≤ F u + ε * u.natAbs := by
      by_contra! hu'
      exact gt.not_ge (maximal u (fin.mem_toFinset.mpr ⟨hu,n.trans gt.le,hu'⟩))
    obtain ⟨u,hu,v,hv,gu,gv,s,t⟩ := step y hy n
    have sum : (u.natAbs : ℝ) + v.natAbs = 4 * y.natAbs := by exact_mod_cast s
    linarith [congrArg (ε * ·) sum,lower u hu gu,lower v hv gv,le_abs_self M]
  obtain ⟨b,hb⟩ := ((Set.finite_Icc (-(N : ℤ)) (N : ℤ)).image F).bddBelow
  refine ⟨min b (-4 * |M|), ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  by_cases h : N ≤ x.natAbs
  · exact (min_le_right _ _).trans (bound x hx h)
  · exact (min_le_left _ _).trans (hb ⟨x,⟨by omega,by omega⟩,rfl⟩)

#print axioms growth
end SymTransfer
