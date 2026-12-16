import Q484.Smooth.MixedTranslate

namespace Q484.Smooth

variable {k N : ℕ} {S : Finset (Finset (Fin k))} {K σ : Type*} [Field K]

def jetSelectionWord (c : ↥S) (r : Fin k) : List (Fin 1) :=
  if r ∈ c.val then [0] else []

theorem jetSelectionWord_length (c : ↥S) (r : Fin k) :
    (jetSelectionWord c r).length ≤ 1 := by
  unfold jetSelectionWord
  split <;> simp

theorem jetSelectionWord_prod (c : ↥S) (z : Fin k → Fin 1 → ℂ) :
    (∏ r, ((jetSelectionWord c r).map (z r)).prod) = ∏ r ∈ c.val, z r 0 := by
  rw [← Finset.prod_subset (Finset.subset_univ c.val)
    (f := fun r => ((jetSelectionWord c r).map (z r)).prod)
    (by intro r _ hr; simp [jetSelectionWord, hr])]
  apply Finset.prod_congr rfl
  intro r hr
  simp [jetSelectionWord, hr]

theorem jetSelectionSymbol (τ : K →+* ℂ) (q : ↥S → ℂ × (σ → ℂ))
    (s : Finset (Fin k)) (v : ↥S → σ → K)
    (hv : ∀ c j, τ (v c j) = (-1 : ℂ) ^ (k - s.card) * (q c).2 j)
    (z : Fin k → Fin 1 → ℂ) :
    ((-1 : ℂ) ^ (k - s.card) • (∑ c : ↥S, (∏ r ∈ c.val, z r 0) • q c)).2 =
      ∑ c : ↥S, (∏ r, ((jetSelectionWord c r).map (z r)).prod) •
        (fun j => τ (v c j)) := by
  rw [Finset.smul_sum]
  change (AddMonoidHom.snd ℂ (σ → ℂ)) (∑ c : ↥S,
    (-1 : ℂ) ^ (k - s.card) • ((∏ r ∈ c.val, z r 0) • q c)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [jetSelectionWord_prod]
  funext j
  change (-1 : ℂ) ^ (k - s.card) * ((∏ r ∈ c.val, z r 0) * (q c).2 j) =
    (∏ r ∈ c.val, z r 0) * τ (v c j)
  rw [hv, mul_left_comm]

theorem jetSelectionSymbol_signed (τ : K →+* ℂ) (q : ↥S → ℂ × (σ → ℂ))
    (s : Finset (Fin k)) (v : ↥S → σ → K)
    (hv : ∀ c j, τ (v c j) = (-1 : ℂ) ^ (k - s.card) * (q c).2 j)
    (f : Fin k → Fin N) :
    (signedPhase (fun x => ∑ c : ↥S, (∏ r ∈ c.val, x r) • q c) s
      (fun r => (f r).val)).2 =
      ∑ c : ↥S, (∏ r, ((jetSelectionWord c r).map
        (fun _ => ((f r).val : ℂ))).prod) • (fun j => τ (v c j)) := by
  simpa only [signedPhase, Fintype.card_fin, Int.cast_natCast] using
    jetSelectionSymbol τ q s v hv (fun r _ => ((f r).val : ℂ))

end Q484.Smooth
