import Q473Plus.Lie.ResidualBound

namespace Q473Plus.Lie.Grid
open Triple

variable {r : ℕ}

theorem pos3_surjective (j : Fin (3*r)) : ∃ t i, pos3 t i = j := by
  obtain ⟨⟨t,i⟩,h⟩ := (finProdFinEquiv : Fin 3 × Fin r ≃ Fin (3*r)).surjective j
  exact ⟨t,i,h⟩

def pack3 {K : Type} (x : Coords (Fin r → K)) (j : Fin (3*r)) : K :=
  if block3 j = 0 then x.1 (local3 j)
  else if block3 j = 1 then x.2.1 (local3 j)
  else x.2.2 (local3 j)

def tripleEquiv (K : Type) [Field K] (r : ℕ) :
    (Fin (3*r) → K) ≃ₗ[K] Coords (Fin r → K) where
  toFun := unpack3
  invFun := pack3
  left_inv := by
    intro x
    funext j
    obtain ⟨t,i,rfl⟩ := pos3_surjective j
    fin_cases t <;> simp [pack3, unpack3]
  right_inv := by
    intro x
    apply Prod.ext
    · funext i
      simp [unpack3, pack3]
    · apply Prod.ext <;> funext i <;> simp [unpack3, pack3]
  map_add' := by intro x y; rfl
  map_smul' := by intro c x; rfl

@[simp] theorem tripleEquiv_apply {K : Type} [Field K] (x : Fin (3*r) → K) :
    tripleEquiv K r x = unpack3 x := rfl

@[simp] theorem tripleEquiv_symm_apply {K : Type} [Field K] (x : Coords (Fin r → K)) :
    (tripleEquiv K r).symm x = pack3 x := rfl

theorem norm_unpack3 {K : Type} [NormedField K] (x : Fin (3*r) → K) :
    ‖unpack3 x‖ = ‖x‖ := by
  have h (c : ℝ) (hc : 0 ≤ c) : ‖unpack3 x‖ ≤ c ↔ ‖x‖ ≤ c := by
    rw [Prod.norm_def, max_le_iff, Prod.norm_def, max_le_iff]
    simp only [pi_norm_le_iff_of_nonneg hc, unpack3]
    constructor
    · rintro ⟨h0,h1,h2⟩ j
      obtain ⟨t,i,rfl⟩ := pos3_surjective j
      fin_cases t
      · exact h0 i
      · exact h1 i
      · exact h2 i
    · exact fun hx => ⟨fun i => hx (pos3 0 i), fun i => hx (pos3 1 i), fun i => hx (pos3 2 i)⟩
  exact le_antisymm ((h _ (norm_nonneg x)).mpr le_rfl)
    ((h _ (norm_nonneg (unpack3 x))).mp le_rfl)

theorem norm_pack3 {K : Type} [NormedField K] (x : Coords (Fin r → K)) :
    ‖pack3 x‖ = ‖x‖ := by
  have h : unpack3 (pack3 x) = x := (tripleEquiv K r).apply_symm_apply x
  exact (norm_unpack3 (pack3 x)).symm.trans (congrArg norm h)

end Q473Plus.Lie.Grid
