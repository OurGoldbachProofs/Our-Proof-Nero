import Q484.Rank.Extract
import Q484.Rank.Perturb

namespace Q484.Rank

open Module

variable {M V : Type*} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

private theorem rank_step (S : Submodule ℚ (M →ₗ[ℚ] V)) (U : Submodule ℚ M)
    (heval : ∀ u : M, u ≠ 0 → ∀ v : V, ∃ F ∈ S, F u = v)
    (F : M →ₗ[ℚ] V) (hF : F ∈ S)
    (h : finrank ℚ (U.map F) < min (finrank ℚ U) (finrank ℚ V)) :
    ∃ H ∈ S, finrank ℚ (U.map F) < finrank ℚ (U.map H) := by
  classical
  obtain ⟨hs, ht⟩ := lt_min_iff.mp h
  have hr : LinearMap.range (F.comp U.subtype) = U.map F := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hd := (F.comp U.subtype).finrank_range_add_finrank_ker
  rw [hr] at hd
  have hk : 0 < finrank ℚ (LinearMap.ker (F.comp U.subtype)) := by omega
  letI : Nontrivial (LinearMap.ker (F.comp U.subtype)) :=
    Module.finrank_pos_iff.mp hk
  obtain ⟨u, hu⟩ := exists_ne (0 : LinearMap.ker (F.comp U.subtype))
  have hu0 : (u.val : M) ≠ 0 := by
    intro he
    exact hu (Subtype.ext (Subtype.ext he))
  have hFu : F (u.val : M) = 0 := u.property
  have hout : ∃ v : V, v ∉ U.map F := by
    by_contra! hall
    have he : U.map F = ⊤ := top_unique (fun x _ => hall x)
    rw [he, finrank_top] at ht
    exact (lt_irrefl _ ht)
  obtain ⟨v, hv⟩ := hout
  obtain ⟨G, hG, hGu⟩ := heval _ hu0 v
  obtain ⟨f, hf⟩ := extract_independent U F v hv
  obtain ⟨t, ht0, hi⟩ := perturb_independent (fun j => F (f j)) (fun j => G (f j)) v hf
  refine ⟨F + t • G, S.add_mem hF (S.smul_mem t hG), ?_⟩
  let w := fun i : Option (Fin (finrank ℚ (U.map F))) =>
    i.elim v (fun j => F (f j) + t • G (f j))
  have hle : Submodule.span ℚ (Set.range w) ≤ U.map (F + t • G) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    cases i with
    | none =>
      have hm : t • v ∈ U.map (F + t • G) := by
        refine ⟨u.val, u.val.property, ?_⟩
        simp only [LinearMap.add_apply, LinearMap.smul_apply, hFu, hGu, zero_add]
      change v ∈ U.map (F + t • G)
      simpa only [smul_smul, inv_mul_cancel₀ ht0, one_smul] using
        (U.map (F + t • G)).smul_mem t⁻¹ hm
    | some j => exact ⟨f j, (f j).property, rfl⟩
  have hb := Submodule.finrank_mono hle
  change LinearIndependent ℚ w at hi
  rw [finrank_span_eq_card hi] at hb
  simp only [Fintype.card_option, Fintype.card_fin] at hb
  exact hb

/-- Section 11. Reach each rank lower bound by successively perturbing the map. -/
theorem exists_maximal_rank (S : Submodule ℚ (M →ₗ[ℚ] V)) (U : Submodule ℚ M)
    (heval : ∀ u : M, u ≠ 0 → ∀ v : V, ∃ F ∈ S, F u = v) :
    ∃ F ∈ S, finrank ℚ (U.map F) = min (finrank ℚ U) (finrank ℚ V) := by
  have reach : ∀ n : ℕ, n ≤ min (finrank ℚ U) (finrank ℚ V) →
      ∃ F ∈ S, n ≤ finrank ℚ (U.map F) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨0, S.zero_mem, Nat.zero_le _⟩
    | succ n ih =>
      intro hn
      obtain ⟨F, hF, h⟩ := ih (Nat.le_of_succ_le hn)
      by_cases hdone : n.succ ≤ finrank ℚ (U.map F)
      · exact ⟨F, hF, hdone⟩
      obtain ⟨H, hH, hh⟩ := rank_step S U heval F hF (lt_of_lt_of_le (lt_of_not_ge hdone) hn)
      exact ⟨H, hH, Nat.succ_le_of_lt (lt_of_le_of_lt h hh)⟩
  obtain ⟨F, hF, h⟩ := reach _ le_rfl
  exact ⟨F, hF, le_antisymm (le_min (Submodule.finrank_map_le _ _)
    (Submodule.finrank_le _)) h⟩

end Q484.Rank
