import Mathlib

open Set

namespace Q473Plus.Cad

variable {G S X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace S]
  [IrreducibleSpace S]

theorem bounded_degree_images (degree : X → ℕ) (pos : ∀ x, 0 < degree x)
    (point : X → S) (image : X → Subgroup G) (d : ℕ)
    (fixed : ∀ e, 0 < e → e ≤ d →
      ∃ R : Set (Subgroup G), R.Finite ∧
        (∀ x, degree x = e → ∃ H ∈ R, ∃ a : G, image x = H.map (MulAut.conj a).toMonoidHom) ∧
        ∃ U : Set S, IsOpen U ∧ U.Nonempty ∧
          ∀ x, degree x = e → point x ∈ U → IsOpen (image x : Set G)) :
    ∃ R : Set (Subgroup G), R.Finite ∧
      (∀ x, degree x ≤ d → ∃ H ∈ R, ∃ a : G, image x = H.map (MulAut.conj a).toMonoidHom) ∧
      ∃ U : Set S, IsOpen U ∧ U.Nonempty ∧
        ∀ x, degree x ≤ d → point x ∈ U → IsOpen (image x : Set G) := by
  induction d with
  | zero =>
    exact ⟨∅, finite_empty, fun x h => ((pos x).not_ge h).elim, univ, isOpen_univ,
      univ_nonempty, fun x h => ((pos x).not_ge h).elim⟩
  | succ d ih =>
    obtain ⟨R, hr, hrep, U, hu, hne, hopen⟩ :=
      ih (fun e he hd => fixed e he (hd.trans (Nat.le_succ _)))
    obtain ⟨T, ht, hrep', V, hv, hne', hopen'⟩ := fixed (d+1) (Nat.succ_pos _) le_rfl
    have hUV := PreirreducibleSpace.isPreirreducible_univ U V hu hv
      (by simpa using hne) (by simpa using hne')
    refine ⟨R ∪ T, hr.union ht, ?_, U ∩ V, hu.inter hv, by simpa using hUV, ?_⟩
    · intro x hx
      rcases Nat.eq_or_lt_of_le hx with h | h
      · obtain ⟨H, hh, ha⟩ := hrep' x h
        exact ⟨H, Or.inr hh, ha⟩
      · obtain ⟨H, hh, ha⟩ := hrep x (Nat.le_of_lt_succ h)
        exact ⟨H, Or.inl hh, ha⟩
    · intro x hx hp
      rcases Nat.eq_or_lt_of_le hx with h | h
      · exact hopen' x h hp.2
      · exact hopen x (Nat.le_of_lt_succ h) hp.1

theorem conjugacy_index_bound (image : X → Subgroup G) (P : X → Prop)
    (R : Set (Subgroup G)) (hr : R.Finite)
    (hrep : ∀ x, P x → ∃ H ∈ R, ∃ a : G, image x = H.map (MulAut.conj a).toMonoidHom) :
    ∃ b : ℕ, ∀ x, P x → IsOpen (image x : Set G) → (image x).index ≤ b := by
  obtain ⟨b, hb⟩ := (hr.image (fun H => H.index)).bddAbove
  refine ⟨b, fun x hx _ => ?_⟩
  obtain ⟨H, hh, a, ha⟩ := hrep x hx
  rw [ha]
  exact (Subgroup.index_map_equiv (H := H) (MulAut.conj a)).le.trans
    (hb ⟨H, hh, rfl⟩)

end Q473Plus.Cad
