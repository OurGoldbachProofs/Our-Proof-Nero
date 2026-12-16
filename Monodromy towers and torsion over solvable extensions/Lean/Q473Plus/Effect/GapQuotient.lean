import Q473Plus.Effect.SaturatedSplit

namespace Q473Plus.Effect.RankTables
variable {R L : Type*} [Ring R] [AddCommGroup L] [Module R L] {r : ℕ}

theorem split_of_saturated (coord : L ≃+ (Fin r → ℤ)) (S : Submodule R L)
    (inside : ∃ x ∈ S, x ≠ 0) (outside : ∃ x, x ∉ S)
    (sat : ∀ (n : ℤ), n ≠ 0 → ∀ x : L, n • x ∈ S → x ∈ S) :
    Nonempty (SplitData R r L) := by
  have zero (x : L) : S.mkQ x = 0 ↔ x ∈ S := Submodule.Quotient.mk_eq_zero S
  letI : Module.IsTorsionFree ℤ (L ⧸ S) := by
    apply Module.isTorsionFree_iff_smul_eq_zero.mpr
    intro n y h
    obtain ⟨x,rfl⟩ := S.mkQ_surjective y
    rw [← map_zsmul] at h
    by_cases hn : n = 0
    · exact Or.inl hn
    · exact Or.inr ((zero x).mpr (sat n hn x ((zero _).mp h)))
  obtain ⟨x,hx,hne⟩ := inside
  obtain ⟨y,hy⟩ := outside
  letI : Nontrivial (L ⧸ S) := ⟨⟨S.mkQ y,0,mt (zero y).mp hy⟩⟩
  letI : Nontrivial (LinearMap.ker S.mkQ) :=
    ⟨⟨⟨x,(zero x).mpr hx⟩,0,fun h => hne (congrArg Subtype.val h)⟩⟩
  exact split_of_surjection coord S.mkQ S.mkQ_surjective

end Q473Plus.Effect.RankTables
