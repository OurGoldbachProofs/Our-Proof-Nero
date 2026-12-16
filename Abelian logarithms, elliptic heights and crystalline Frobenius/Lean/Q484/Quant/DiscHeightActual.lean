import Q484.Quant.DiscHeightGrid
import Q484.Quant.DiscHeightDescent
import Q484.Quant.DiscHeightSize

namespace Q484.Quant
open Q484.Scales Q484.Tensor Q484.Readout Q484.Local NumberField Module Filter MvPolynomial

set_option maxHeartbeats 1200000 in
/-- The hdisc argument at the same places, nodes, completion maps and
tensor indices as the sampled chain. Only the grid variable type is
fixed before the eventual quantifier. -/
theorem disc_height_actual {V : Type} [Fintype V] {m D : ℕ → ℕ} (h : PaperScale m D)
    {l : ℕ} (hl : 0 < l) {a : ℝ} (ha : 0 < a) (k e : ℕ) (B C : ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ i in atTop,
      ∀ {F I J N W : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I]
        [Fintype J],
      (finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B * ((m i ^ k : ℕ) : ℝ) ^ e →
      ∀ (places : Finset (Ideal (𝓞 F))) (t : ℕ), 0 < t →
      (t : ℝ) ≤ (auxU l (m i) : ℝ)^100 →
      ∀ (L : ↥places → List (Matrix I I (MvPolynomial V F)))
        (E : ↥places → Matrix I J (MvPolynomial V F))
        (point : ↥places → N → V → F)
        (T : Ideal (𝓞 F) → N → (Fin t → I) × (Fin t → J) → F)
        (P : ↥places → W → MvPolynomial V F) (d : ℕ) (Hc Hp : ℝ),
      (d : ℝ) ≤ (m i : ℝ) * smoothR (m i)^C →
      Hc ≤ (m i : ℝ) * smoothR (m i)^C → Hp ≤ smoothR (m i)^c →
      (∀ v w, (P v w).totalDegree ≤ d) →
      (∀ v, jointEnvelope (K := F) (fun z => ∃ w b, (P v w).coeff b = z) Hc) →
      (∀ v n, jointEnvelope (K := F) (fun z => ∃ x, point v n x = z) Hp) →
      (∀ v, (((L v).length + 1 : ℕ) : ℝ) ≤ 5 * (auxU l (m i) : ℝ)) →
      (∀ v x y, ∃ w, P v w = E v x y) →
      (∀ v, ∀ A ∈ L v, ∀ x y, ∃ w, P v w = A x y) →
      ∀ (Kv : ↥places → Type) [∀ v, Field (Kv v)] (embed : ∀ v, F →+* Kv v)
        (layers : ∀ v, List (Matrix I I (MvPolynomial V (Kv v))))
        (terminal : ∀ v, Matrix I J (MvPolynomial V (Kv v)))
        (nodes : ∀ v, N → V → Kv v),
      (∀ v, layers v = (L v).map (fun A => A.map (MvPolynomial.map (embed v)))) →
      (∀ v, terminal v = (E v).map (MvPolynomial.map (embed v))) →
      (∀ v n, nodes v n = embed v ∘ point v n) →
      (∀ (v : ↥places) n j, embed v (T v.val n j) =
        pathTensor (((layers v).prod * terminal v).map (eval (nodes v n))) j.1 j.2) →
      ∀ radius b : ℝ, 1 ≤ radius → 1 ≤ b →
      ∀ v ∈ places, ∀ n, ∀ ht : ∃ j, T v n j ≠ 0,
        discCost (shiftFraction (upperQ a (m i) (D i)) (T v n) ht) ≤
          precision a (m i) (D i) * radius ^ (b - 1) := by
  filter_upwards [disc_height_grid h hl ha k e B (C + c + 1),
    disc_height_size h (Fintype.card V) C hc] with i hi hs
  intro F I J N W _ _ _ _ _ hfield places t ht ht' L E point T P d Hc Hp
    hd' hC hP hd hcoeff hp hlen hE hL Kv _ embed layers terminal nodes hla hterm hn hT
  exact hi hfield places t ht ht' L E point T P d Hc Hp (hs d Hc Hp hd' hC hP)
    hd hcoeff hp hlen hE hL (fun v n => disc_grid_descent (embed v) (L v) (E v)
      (point v n) (T v.val n) (layers v) (terminal v) (nodes v n) (hla v) (hterm v)
      (hn v n) (hT v n))

end Q484.Quant
