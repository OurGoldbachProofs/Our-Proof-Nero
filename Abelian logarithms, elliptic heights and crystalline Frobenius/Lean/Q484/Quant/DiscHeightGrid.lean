import Q484.Quant.DiscHeightChain
import Q484.Local.JetEnvelope

namespace Q484.Quant
open Q484.Scales Q484.Tensor Q484.Readout Q484.Local NumberField Module Filter MvPolynomial

set_option maxHeartbeats 1200000 in
/-- Grid form of the discriminant bound. P may contain the entries of
all layers and the endpoint in any indexing. No estimate is needed on
the height of the product, the entries after evaluation or their powers. -/
theorem disc_height_grid {m D : ℕ → ℕ} (h : PaperScale m D)
    {l : ℕ} (hl : 0 < l) {a : ℝ} (ha : 0 < a) (k e : ℕ) (B C : ℝ) :
    ∀ᶠ i in atTop,
      ∀ {F I J N V W : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I]
        [Fintype J] [Fintype V],
      (finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B * ((m i ^ k : ℕ) : ℝ) ^ e →
      ∀ (places : Finset (Ideal (𝓞 F))) (t : ℕ), 0 < t →
      (t : ℝ) ≤ (auxU l (m i) : ℝ)^100 →
      ∀ (L : ↥places → List (Matrix I I (MvPolynomial V F)))
        (E : ↥places → Matrix I J (MvPolynomial V F))
        (point : ↥places → N → V → F)
        (T : Ideal (𝓞 F) → N → (Fin t → I) × (Fin t → J) → F)
        (P : ↥places → W → MvPolynomial V F) (d : ℕ) (Hc Hp : ℝ),
      Hc + Hp * d + Real.log (((d : ℝ) + 1) ^ Fintype.card V) ≤
        (m i : ℝ) * smoothR (m i)^C * Real.log 2 →
      (∀ v w, (P v w).totalDegree ≤ d) →
      (∀ v, jointEnvelope (K := F) (fun z => ∃ w b, (P v w).coeff b = z) Hc) →
      (∀ v n, jointEnvelope (K := F) (fun z => ∃ x, point v n x = z) Hp) →
      (∀ v, (((L v).length + 1 : ℕ) : ℝ) ≤ 5 * (auxU l (m i) : ℝ)) →
      (∀ v x y, ∃ w, P v w = E v x y) →
      (∀ v, ∀ A ∈ L v, ∀ x y, ∃ w, P v w = A x y) →
      (∀ (v : ↥places) n j, T v.val n j =
        pathTensor (((L v).prod * E v).map (eval (point v n))) j.1 j.2) →
      ∀ radius b : ℝ, 1 ≤ radius → 1 ≤ b →
      ∀ v ∈ places, ∀ n, ∀ ht : ∃ j, T v n j ≠ 0,
        discCost (shiftFraction (upperQ a (m i) (D i)) (T v n) ht) ≤
          precision a (m i) (D i) * radius ^ (b - 1) := by
  filter_upwards [disc_height_chain h hl ha k e B C] with i hi
  intro F I J N V W _ _ _ _ _ _ hfield places t ht ht' L E point T P d Hc Hp
    hcost hd hc hp hlen hE hL hT
  refine hi hfield places t ht ht'
    (fun v n => (L v).map fun A => A.map (eval (point v n)))
    (fun v n => (E v).map (eval (point v n))) T
    (fun v n z => ∃ w, eval (point v n) (P v w) = z) ?_ ?_ ?_ ?_ ?_
  · intro v n
    obtain ⟨f, g, hf, hg, hfin, hinf, h⟩ :=
      jetEnvelope (P v) (point v n) (fun z => ∃ w, eval (point v n) (P v w) = z)
        d Hc Hp (hd v) (hc v) (hp v n) (fun _ h => h)
    exact ⟨f, g, hf, hg, hfin, hinf, fun s => (h s).trans hcost⟩
  · intro v n
    simpa only [List.length_map] using hlen v
  · intro v n x y
    obtain ⟨w, hw⟩ := hE v x y
    exact ⟨w, congrArg (eval (point v n)) hw⟩
  · intro v n A hA x y
    obtain ⟨A', hA', rfl⟩ := List.mem_map.mp hA
    obtain ⟨w, hw⟩ := hL v A' hA' x y
    exact ⟨w, congrArg (eval (point v n)) hw⟩
  · intro v n j
    rw [hT, pathValuesMap]

end Q484.Quant
