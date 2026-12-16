import Q473Plus.Exact.FullOpen

namespace Q473Plus.Exact
open Filter Topology

variable {p : ℕ} [Fact p.Prime] {V I : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [Module ℤ_[p] V]
    [IsScalarTower ℤ_[p] ℚ_[p] V] [CompleteSpace V] [ContinuousSMul ℤ_[p] V]
    [Finite I] {J : I → Type*} [∀ i, Finite (J i)]

theorem commonInner (L : ℕ → Submodule ℤ_[p] V)
    (B : I → Submodule ℚ_[p] V) (decomp : ⨆ i, B i = ⊤)
    (W : ∀ i, J i → Submodule ℤ_[p] V) (fg : ∀ i j, (W i j).FG)
    (full : ∀ i j, B i ≤ Submodule.span ℚ_[p] (W i j : Set V))
    (inside : ∀ᶠ n in atTop, ∀ i, ∃ j, W i j ≤ L n) :
    ∃ U : Submodule ℤ_[p] V, (U : Set V) ∈ 𝓝 0 ∧ ∀ᶠ n in atTop, U ≤ L n := by
  classical
  let T := fun a : (∀ i, J i) => ⨆ i, W i (a i)
  have big (a : ∀ i, J i) : (T a : Set V) ∈ 𝓝 0 := by
    apply openOfFull
    · apply IsCompact.isClosed
      apply Submodule.isCompact_of_fg
      exact Submodule.fg_iSup (fun i => W i (a i)) (fun i => fg i (a i))
    · apply eq_top_iff.mpr
      rw [← decomp]
      apply iSup_le
      intro i
      exact (full i (a i)).trans (Submodule.span_mono
        (show W i (a i) ≤ T a from le_iSup (fun j => W j (a j)) i))
  refine ⟨⨅ a, T a,?_,?_⟩
  · filter_upwards [eventually_all.mpr big] with x hx
    rw [SetLike.mem_coe,Submodule.mem_iInf]
    exact hx
  · filter_upwards [inside] with n hn
    choose a ha using hn
    exact (iInf_le T a).trans (iSup_le ha)

end Q473Plus.Exact


