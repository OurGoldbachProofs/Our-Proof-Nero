import Q473Plus.Exact.ResidualSplit
namespace Q473Plus.Exact
open Module Set Filter
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
local notation "Lat" => LinearMap.range (integralInclusion (p := p) (ι := N))

theorem direct_split [CompactSpace H] {I : Type} (W : I → Submodule ℚ_[p] (N → ℚ_[p]))
    (simple : ∀ i, simpleUnder (transposeDual H) ⊤ (W i))
    (cover : ⨆ i, W i = ⊤) :
    ∃ P : Module.End ℤ_[p] (N → ℚ_[p]),
      ∀ᶠ n in atTop, let D := differencesOn (rationalTranspose H) Lat (⋂ n, closedLevel H n)
                     let M := differencesOn (rationalTranspose H) (Submodule.map P Lat) (closedLevel H n)
                     (integralCoinvariants H n).map integralInclusion = D ⊔ M ∧ Disjoint D M := by
  obtain ⟨P,comm,proj,fixes,_,eq⟩ := residual_split H W simple cover
  refine ⟨P,?_⟩
  filter_upwards [eq] with n hn
  refine ⟨hn,Submodule.disjoint_def.mpr ?_⟩
  have ker : differencesOn (rationalTranspose H) Lat (⋂ k, closedLevel H k) ≤ LinearMap.ker P := by
    apply (differencesOn_le _ _ _ _).mpr
    intro g hg x _
    rw [LinearMap.mem_ker,map_sub,comm,fixes g hg,sub_self]
  have ran : differencesOn (rationalTranspose H) (Submodule.map P Lat) (closedLevel H n) ≤
      LinearMap.range P := by
    apply (differencesOn_le _ _ _ _).mpr
    rintro g _ _ ⟨x,_,rfl⟩
    exact ⟨rationalTranspose H g x - x,by rw [map_sub,comm]⟩
  intro x hx hy
  obtain ⟨y,he⟩ := ran hy
  have h : P x = 0 := ker hx
  rwa [← he,proj,he] at h
end Q473Plus.Exact
