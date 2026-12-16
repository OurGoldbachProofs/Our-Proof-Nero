import Q484.ExtensionsFull.Node
import Q484.ExtensionsFull.Orient
import Q484.Quant.StationCoordinate
import Q484.TraceFull.Weighted

namespace Q484.ExtensionsFull
open NumberField Q484.Upper Q484.Criterion Q484.Quant Q484.Spectral Q484.Tensor
open Q484.Readout Q484.Division Q484.Smooth Q484.TraceFull
open scoped NumberField Classical

variable {F L Core Rep : Type} [Field F] [NumberField F] [Fintype L]
  [Fintype Core] [DecidableEq Core] [Fintype Rep] [DecidableEq Rep]
  {H m N s copies digits width : ℕ} {entryBound budget : ℝ}
abbrev SliceArray (H m N s : ℕ) (F : Type) :=
  Matrix (sliceWords m s × sliceEndpoint H m N s) (sliceEndpoint H m N s) F

theorem select_exact {V : Type} (good : V → Prop)
    (sample : V → SliceArray H m N s ℂ) (ε : ℝ)
    (h : ∀ z, good z →
      RegisterModel Core Rep H m N s copies digits width entryBound budget ε (sample z)) :
    ∃ Y : V → SliceArray H m N s ℂ, ∀ z, good z →
      RegisterModel Core Rep H m N s copies digits width entryBound budget 0 (Y z) ∧
      ∀ i j, ‖sample z i j - Y z i j‖ ≤ ε := by
  have one (z : V) : ∃ Y : SliceArray H m N s ℂ, good z →
      RegisterModel Core Rep H m N s copies digits width entryBound budget 0 Y ∧
      ∀ i j, ‖sample z i j - Y i j‖ ≤ ε := by
    by_cases hz : good z
    · obtain ⟨b,c,r,l,y,hb,hc,he,hr,hl,hy,eq⟩ := h z hz
      exact ⟨y,fun _ => ⟨⟨b,c,r,l,y,hb,hc,he,hr,hl,fun i j => by simp,eq⟩,hy⟩⟩
    · exact ⟨0,fun hh => (hz hh).elim⟩
  choose Y hY using one
  exact ⟨Y,hY⟩

abbrev Row (m s : ℕ) := Fin 3 → Fin (m*s) → Fin 2
abbrev Col (H m N s : ℕ) := Fin 2 → Fin (Fintype.card (sliceData H m N s))

set_option maxHeartbeats 4500000 in
theorem register_trace (fw : Q484.Local.complexBallApproximation F)
    (imag : F) (himag : imag ^ 2 = -1)
    (q t : ℕ) (places : Finset (Ideal (𝓞 F))) (hs : ∀ v ∈ places, v.IsMaximal)
    (ξ : F) (A : ((Fin t → Row m s) × (Fin t → Col H m N s)) → F)
    (sample : Ideal (𝓞 F) → L → SliceArray H m N s F)
    (T : Ideal (𝓞 F) → L → ((Fin t → Row m s) × (Fin t → Col H m N s)) → F)
    (hT : ∀ v ∈ places, ∀ i r c, T v i (r,c) =
      ∏ k : Fin t, readMatrix (sample v i) (r k,c k))
    (c : Ideal (𝓞 F) → L → F)
    (res : ∀ M ∈ places, M.IsMaximal → ∀ j,
      localMultiple (2 ^ q) (nodeRing F M : Set F)
        (ξ * (A j - ∑ i, c M i * T M i j)))
    (out : ∀ M : Ideal (𝓞 F), M.IsMaximal → M ∉ places → ∀ j,
      localMultiple (2 ^ q) (nodeRing F M : Set F) (ξ * A j))
    (P R B C : ℝ) (hp : 0 < P) (hr : 2 ≤ R)
    (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    (hconj : ∀ v ∈ places, ∀ i σ, good v i σ → good v i (conjEmbedding σ))
    (hweight : ∀ v ∈ places, ∀ i, R ^ (-C) * (Module.finrank ℚ F : ℝ) ≤
        ((Finset.univ.filter (good v i)).card : ℝ))
    (hdisc : ∀ v ∈ places, ∀ i, ∀ ht : ∃ j, T v i j ≠ 0,
      discCost (shiftFraction q (T v i) ht) ≤ P * R ^ (B - 1))
    (M : ℝ) (hm : 0 ≤ M)
    (hx : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) a b, ‖σ (sample v i a b)‖ ≤ M)
    (hsize : Real.logb 2 (1 + (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ)) +
      Real.logb 2 (1 + Real.sqrt (Fintype.card ((Fin t → Row m s) × (Fin t → Col H m N s)))) +
      (t : ℝ) * Real.logb 2 (2 + M) ≤ P * R ^ (B - 1))
    (D : ℝ)
    (model : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ), good v i σ →
      RegisterModel Core Rep H m N s copies digits width entryBound budget
        ((2 : ℝ) ^ (-(P * R ^ D))) ((sample v i).map σ)) :
    ∃ Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray H m N s ℂ,
      (∀ v i σ a b, Y v i (conjEmbedding σ) a b = star (Y v i σ a b)) ∧
      (∀ v ∈ places, ∀ i σ, good v i σ →
        RegisterModel Core Rep H m N s copies digits width entryBound budget 0 (Y v i σ)) ∧
    ∃ lift : Ideal (𝓞 F) → L → F,
      (∀ j, ∃ n : ℤ, (Algebra.trace ℚ F
        (rawTraceArray places (fun _ => Finset.univ) ξ A lift T j) : ℝ) = 2 ^ q * (n : ℝ)) ∧
      (∀ v ∈ places, ∀ i, ‖rawVector (lift v i) (T v i) -
        ∑ σ ∈ Finset.univ.filter (good v i), σ (lift v i) •
          sampleTensorFrob (stationRead (H := H) (m := m) (N := N) (s := s) entryRead)
            t (fun ab => Y v i σ ab.1 ab.2)‖ ≤ discTraceError P R B C D) ∧
      ∀ v ∈ places, ∀ i, ∀ σ ∈ Finset.univ.filter (good v i),
        ‖σ (lift v i)‖ ≤ (2 : ℝ) ^ (P * R ^ (B + C + 2)) := by
  let V := Ideal (𝓞 F) × L × (F →ₐ[ℚ] ℂ)
  obtain ⟨Z,hZ⟩ := select_exact (fun z : V => z.1 ∈ places ∧ good z.1 z.2.1 z.2.2)
    (fun z => (sample z.1 z.2.1).map z.2.2) _
    (fun z hz => model z.1 hz.1 z.2.1 z.2.2 hz.2)
  let Y := fun v i => orient imag (fun σ => Z (v,i,σ))
  have hY (v) (hv : v ∈ places) (i σ) (hσ : good v i σ) :
      RegisterModel Core Rep H m N s copies digits width entryBound budget 0 (Y v i σ) ∧
      ∀ a b, ‖σ (sample v i a b) - Y v i σ a b‖ ≤ (2 : ℝ) ^ (-(P * R ^ D)) := by
    unfold Y
    rcases orient_cases imag (fun τ => Z (v,i,τ)) σ with eq | eq
    · rw [eq]
      exact hZ (v,i,σ) ⟨hv,hσ⟩
    · rw [eq]
      obtain ⟨h₁,h₂⟩ := hZ (v,i,conjEmbedding σ) ⟨hv,hconj v hv i σ hσ⟩
      refine ⟨registerModel_conj h₁,fun a b => ?_⟩
      have hh := h₂ a b
      change ‖star (σ (sample v i a b)) - Z (v,i,conjEmbedding σ) a b‖ ≤ _ at hh
      change ‖σ (sample v i a b) - star (Z (v,i,conjEmbedding σ) a b)‖ ≤ _
      rw [← norm_star, star_sub, star_star]
      exact hh
  refine ⟨Y,fun v i => orient_conj imag himag _,fun v hv i σ hσ => (hY v hv i σ hσ).1, ?_⟩
  refine weightedTrace fw q t places hs ξ A T c res out P R B C hp hr good hconj
    hweight hdisc (stationRead (H := H) (m := m) (N := N) (s := s) entryRead)
    (fun r a => entryRead_norm _ _) (fun v i σ ab => σ (sample v i ab.1 ab.2))
    ?_ M hm ?_ hsize D (fun v i σ ab => Y v i σ ab.1 ab.2) ?_
  · intro v hv i σ r a
    rw [hT v hv i r a]
    exact read_site (sample v i) σ r a
  · intro v hv i σ
    apply (pi_norm_le_iff_of_nonneg hm).mpr
    intro j
    exact hx v hv i σ j.1 j.2
  · intro v hv i σ hσ
    exact (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ (-(P * R ^ D)))).mpr
      fun j => (hY v hv i σ hσ).2 j.1 j.2

end Q484.ExtensionsFull
