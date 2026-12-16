import Q484.Quant.DiscHeightMixed
import Q484.Quant.LocalStationRead

namespace Q484.Quant
open Q484.Scales Q484.Tensor Q484.Readout Q484.Local NumberField Module Filter MvPolynomial
open Q484.Criterion Q484.Spectral Q484.Smooth
open scoped Classical

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
/-- The sampled station uses the coefficient envelope only once, before
reindexing its entries and forming the tensor power. -/
theorem disc_height_station {V : Type} [Fintype V] {m D : ℕ → ℕ} (h : PaperScale m D)
    {l : ℕ} (hl : 0 < l) {α a : ℝ} (hα : 0 < α) (hαa : α ≤ a) (k e : ℕ) (B C : ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ i in atTop,
      ∀ {F : Type} [Field F] [NumberField F],
      (finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B * ((m i ^ k : ℕ) : ℝ) ^ e →
      ∀ (places : Finset (Ideal (𝓞 F))) (t : ℕ), 0 < t →
      (t : ℝ) ≤ (auxU l (m i) : ℝ)^100 →
      ∀ (H rows N s g : ℕ)
        (term : Ideal (𝓞 F) → Matrix (sliceWords rows s × sliceEndpoint H rows N s)
          (sliceEndpoint H rows N s) (MvPolynomial V F))
        (grid : Ideal (𝓞 F) → V → Fin g → F) (d : ℕ) (Hc Hp : ℝ),
      (d : ℝ) ≤ (m i : ℝ) * smoothR (m i)^C →
      Hc ≤ (m i : ℝ) * smoothR (m i)^C → Hp ≤ smoothR (m i)^c →
      (∀ v ∈ places, ∀ x y, (term v x y).totalDegree ≤ d) →
      (∀ v ∈ places, jointEnvelope (K := F) (fun z => ∃ x y b, (term v x y).coeff b = z) Hc) →
      (∀ v ∈ places, ∀ n : V → Fin g,
        jointEnvelope (K := F) (fun z => ∃ x, grid v x (n x) = z) Hp) →
      ∀ radius b : ℝ, 1 ≤ radius → 1 ≤ b →
      ∀ v ∈ places, ∀ n : V → Fin g,
        ∀ ht : ∃ j, stationTensor t ((term v).map (eval (fun x => grid v x (n x)))) j ≠ 0,
        discCost (shiftFraction (upperQ α (m i) (D i))
          (stationTensor t ((term v).map (eval (fun x => grid v x (n x))))) ht) ≤
          precision ((a + α) / 2) (m i) (D i) * radius ^ (b - 1) := by
  filter_upwards [disc_height_mixed (V := V) h hl hα hαa k e B C hc] with i hi
  intro F _ _ hfield places t ht ht' H rows N s g term grid d Hc Hp hd' hC hP hd hcoeff hp
  have hu : 1 ≤ (auxU l (m i) : ℝ) := by
    have hne : auxU l (m i) ≠ 0 := by
      intro hz
      rw [hz, Nat.cast_zero, zero_pow (by decide : 100 ≠ 0)] at ht'
      exact (not_lt_of_ge ht') (by exact_mod_cast ht)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
  refine hi (I := Fin 3 → Fin (rows*s) → Fin 2)
    (J := Fin 2 → Fin (Fintype.card (sliceData H rows N s))) (N := V → Fin g)
    (W := (sliceWords rows s × sliceEndpoint H rows N s) × sliceEndpoint H rows N s)
    hfield places t ht ht' (fun _ => [])
    (fun v => stationMatrix (term v.val)) (fun v n x => grid v.val x (n x))
    (fun v n => stationTensor t ((term v).map (eval (fun x => grid v x (n x)))))
    (fun v w => term v.val w.1 w.2) d Hc Hp hd' hC hP
    (fun v w => hd v.val v.property w.1 w.2) ?_ (fun v => hp v.val v.property)
    ?_ ?_ ?_ (fun _ => F) (fun _ => RingHom.id F) (fun _ => [])
    (fun v => (stationMatrix (term v.val)).map (MvPolynomial.map (RingHom.id F)))
    (fun v n x => grid v.val x (n x)) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) ?_
  · intro v
    simpa only [Prod.exists] using hcoeff v.val v.property
  · intro v
    simp only [List.length_nil, zero_add, Nat.cast_one]
    linarith
  · intro v x y
    let w := sliceCoords H rows N s (x,y)
    exact ⟨((w.1,w.2.1),w.2.2), rfl⟩
  · intro v A hA
    simp at hA
  · intro v n j
    simp only [List.prod_nil, Matrix.one_mul, RingHom.id_apply, stationTensor,
      pathTensor, Matrix.of_apply, Matrix.map_apply, stationMatrix]
    exact Finset.prod_congr rfl fun _ _ =>
      pathEvalMap (RingHom.id F) (fun x => grid v.val x (n x)) _

end Q484.Quant
