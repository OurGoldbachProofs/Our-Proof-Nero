import Q473Plus.Exact.PhaseFull
namespace Q473Plus.Exact
open Filter
variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[p] V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]

theorem phase_family (F : ℕ → Submodule ℤ_[p] V) (fin : Finite (Set.range F))
    (full : ∀ᶠ n in atTop, (F n).FG ∧ Submodule.span ℚ_[p] (F n : Set V) = ⊤)
    (q : ℕ) (per : ∀ᶠ n in atTop, F (n+q) = F n) :
    ∃ (S J : Type) (_ : Finite S) (_ : Fintype J) (u : ℕ → S) (w : S → J → V),
      (∀ᶠ n in atTop, u (n+q) = u n) ∧
      (∀ᶠ n in atTop, F n = Submodule.span ℤ_[p] (Set.range (w (u n)))) ∧
      ∀ s, Submodule.span ℚ_[p] (Set.range (w s)) = ⊤ := by
  classical
  obtain ⟨m,hm⟩ := eventually_atTop.1 full
  let S := {s : Set.range F // s.val.FG ∧ Submodule.span ℚ_[p] (s.val : Set V) = ⊤}
  let u : ℕ → S := fun n => ⟨⟨F (max m n),_,rfl⟩,hm _ (le_max_left m n)⟩
  letI : Fintype S := Fintype.ofFinite S
  choose k f hf using fun s : S => Submodule.fg_iff_exists_fin_generating_family.mp s.property.1
  let J := Σ s : S, Fin (k s)
  let w : S → J → V := fun s j => if e : j.1 = s then f s (e ▸ j.2) else 0
  have gen (s : S) : Submodule.span ℤ_[p] (Set.range (w s)) = s.val.val := by
    rw [← hf s]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨t,j⟩,rfl⟩
      by_cases h : t = s
      · subst t
        simpa [w] using (Submodule.subset_span (R := ℤ_[p]) (s := Set.range (f s)) (Set.mem_range_self j))
      · simp [w,h]
    · apply Submodule.span_mono
      rintro _ ⟨j,rfl⟩
      exact ⟨⟨s,j⟩,by simp [w]⟩
  refine ⟨S,J,inferInstance,inferInstance,u,w,?_,?_,?_⟩
  · filter_upwards [per,eventually_ge_atTop m] with n hn h
    apply Subtype.ext
    apply Subtype.ext
    simpa [u,max_eq_right h,max_eq_right (show m ≤ n+q by omega)] using hn
  · filter_upwards [eventually_ge_atTop m] with n h
    rw [gen]
    simp [u,max_eq_right h]
  · intro s
    apply top_unique
    rw [← s.property.2]
    apply Submodule.span_le.mpr
    change s.val.val ≤ (Submodule.span ℚ_[p] (Set.range (w s))).restrictScalars ℤ_[p]
    rw [← gen]
    exact Submodule.span_le.mpr (fun _ h => Submodule.subset_span h)
end Q473Plus.Exact
