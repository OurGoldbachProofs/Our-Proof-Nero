import Q484.Quant.DiscHeight
import Q484.Local.EnvelopeIdeal

namespace Q484.Quant
open Q484.Scales Q484.Smooth Q484.Tensor Q484.Readout Q484.Local NumberField Module Filter

theorem disc_path_of_embedding {F K I J : Type} [Field F] [Field K]
    [Fintype I] [DecidableEq I] {t : ℕ} (σ : F →+* K)
    (L : List (Matrix I I F)) (E : Matrix I J F)
    (T : (Fin t → I) × (Fin t → J) → F) (M : Matrix I J K)
    (hm : ∀ x y, σ ((L.prod * E) x y) = M x y)
    (he : ∀ j, σ (T j) = pathTensor M j.1 j.2) :
    ∀ j, T j = pathTensor (L.prod * E) j.1 j.2 := by
  intro j
  apply σ.injective
  rw [he]
  simp only [pathTensor, Matrix.of_apply, map_prod, hm]

set_option maxHeartbeats 800000 in
/-- The same finite-place envelope supplies an ideal for all the actual
matrix entries at every place and grid node. The matrix identities may
be checked in the completions, since their embeddings are injective. -/
theorem disc_height_chain {m D : ℕ → ℕ} (h : PaperScale m D)
    {l : ℕ} (hl : 0 < l) {a : ℝ} (ha : 0 < a) (k e : ℕ) (B C : ℝ) :
    ∀ᶠ i in atTop,
      ∀ {F I J N : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I] [Fintype J],
      (finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B * ((m i ^ k : ℕ) : ℝ) ^ e →
      ∀ (places : Finset (Ideal (𝓞 F))) (t : ℕ), 0 < t →
      (t : ℝ) ≤ (auxU l (m i) : ℝ)^100 →
      ∀ (L : ↥places → N → List (Matrix I I F)) (E : ↥places → N → Matrix I J F)
        (T : Ideal (𝓞 F) → N → (Fin t → I) × (Fin t → J) → F)
        (family : ↥places → N → F → Prop),
      (∀ v n, jointEnvelope (family v n) ((m i : ℝ) * smoothR (m i)^C * Real.log 2)) →
      (∀ v n, (((L v n).length + 1 : ℕ) : ℝ) ≤ 5 * (auxU l (m i) : ℝ)) →
      (∀ v n x y, family v n (E v n x y)) →
      (∀ v n, ∀ A ∈ L v n, ∀ x y, family v n (A x y)) →
      (∀ (v : ↥places) n j, T v.val n j = pathTensor ((L v n).prod * E v n) j.1 j.2) →
      ∀ radius b : ℝ, 1 ≤ radius → 1 ≤ b →
      ∀ v ∈ places, ∀ n, ∀ ht : ∃ j, T v n j ≠ 0,
        discCost (shiftFraction (upperQ a (m i) (D i)) (T v n) ht) ≤
          precision a (m i) (D i) * radius ^ (b - 1) := by
  filter_upwards [disc_budget h hl ha k e C, h.m_top.eventually (eventually_gt_atTop 0),
    (tendsto_natCast_atTop_atTop.comp h.m_top).eventually (eventually_ge_atTop B)]
    with i hb hm hB
  intro F I J N _ _ _ _ _ hfield places t ht ht' L E T family henv hlen hE hL hT
    radius b hr hb' v hv n hn
  let w : ↥places := ⟨v, hv⟩
  obtain ⟨G, hG, hnorm, hclear⟩ := jointEnvelope.ideal (henv w n)
  refine le_trans ?_ (le_mul_of_one_le_right
    (show 0 ≤ precision a (m i) (D i) by unfold precision; positivity)
    (Real.one_le_rpow hr (sub_nonneg.mpr hb')))
  refine disc_path_cost hm hB hfield _ t ht (L w n) (E w n) (T v n) (hT w n)
    (fun _ : Unit => G) {()} (fun _ _ => hG)
    (fun x y => ⟨(), by simp, hclear _ (hE w n x y)⟩)
    (fun A hA x y => ⟨(), by simp, hclear _ (hL w n A hA x y)⟩) ?_ hn
  simpa only [Finset.sum_singleton] using
    hb t ((L w n).length + 1) (normalizedLogNorm G) ht' (hlen w n) hnorm

end Q484.Quant
