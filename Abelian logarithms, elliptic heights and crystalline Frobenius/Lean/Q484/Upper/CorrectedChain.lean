import Q484.Upper.SelectedChain

namespace Q484.Upper
open Q484.Smooth Q484.Compression Q484.Quant

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable {J L S : Type} [Fintype J] [DecidableEq J]
  {X Y : J → Type} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
  [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]

/-- The same additive station correction is kept before and after changing
the letters. Its rank is charged once per selected station. -/
theorem correctedChain {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {s d : ℕ}
    (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K) (base : Entry s d → K)
    (U V : L → ∀ j, Matrix (X j) (X j) ℂ)
    (terms : S → List (ℂ × List L)) (word : (Fin s → Fin 2) → List S)
    (out : Matrix (ChainEnd s d) (∀ j, X j) ℂ)
    (input : Matrix (∀ j, X j) (ChainEnd s d) ℂ)
    (corr : S → Matrix (∀ j, X j) (∀ j, X j) ℂ)
    (actual : ∀ k, orbitEmbedding τ g (base k) =
      orbitSlice (fun a => station (fun l => piMatrix (U l)) (terms a) + corr a) word out input k)
    (b δ : J → ℝ) (R P C loss precision : ℝ)
    (hB : 1 ≤ ∏ j, b j) (hd : 0 ≤ ∑ j, δ j) (hp : 0 ≤ P) (hc : 0 ≤ C)
    (h : ∀ l j x y, entryApprox (b j) (δ j * b j) (U l j x y) (V l j x y))
    (T : ℝ) (hT : ∀ a x y, ‖corr a x y‖ ≤ T) (hR : P * (∏ j, b j) + T ≤ R)
    (ho : ∀ x y, ‖out x y‖ ≤ R) (hi : ∀ x y, ‖input x y‖ ≤ R)
    (hs : ∀ a, stationCost (Fintype.card (∀ j, X j)) (∏ j, b j) (terms a) ≤ P)
    (hw : ∀ w, (Fintype.card (∀ j, X j) : ℝ) * R *
      ((Fintype.card (∀ j, X j) : ℝ) ^ (word w).length * ((word w).length + 1 : ℕ) *
        R ^ (word w).length) * P ≤ C)
    (hcost : (Fintype.card (Entry s d) : ℝ) * C ≤ (2 : ℝ) ^ loss)
    (hprec : ((∑ j, δ j) * ∏ j, b j) * (2 : ℝ)^loss ≤ (2 : ℝ)^(-precision))
    (f : L → ∀ j, Y j → ℂ) (r : L → J → ℕ) (I Q : J → ℝ) (D : ℝ)
    (sel : ∀ j, ∃ i : Matrix (Y j) (X j) ℂ, ∃ p : Matrix (X j) (Y j) ℂ,
      p * i = 1 ∧ (∀ x y, ‖i x y‖ ≤ I j) ∧ (∀ x y, ‖p x y‖ ≤ Q j) ∧
      ∀ l, (i * V l j * p - Matrix.diagonal (f l j)).rank ≤ r l j) :
    let cost := fun l => ∑ j, r l j * ∏ k ∈ Finset.univ.erase j, Fintype.card (Y k)
    let main := fun a => station
      (fun l => Matrix.diagonal (fun y : ∀ j, Y j => ∏ j, f l j (y j))) (terms a)
    let model := orbitSlice (fun a => station (fun l => piMatrix (V l)) (terms a) + corr a)
      word out input
    (∀ a x y, ‖main a x y‖ ≤ D) →
    Nonempty (ChainData τ g base model precision) ∧
    ∃ left : Matrix (ChainEnd s d) (∀ j, Y j) ℂ,
    ∃ right : Matrix (∀ j, Y j) (ChainEnd s d) ℂ,
    ∃ correction : S → Matrix (∀ j, Y j) (∀ j, Y j) ℂ,
    (∀ e y, ‖left e y‖ ≤ (∏ j, (Fintype.card (X j) : ℝ)) * (R * ∏ j, Q j)) ∧
    (∀ y e, ‖right y e‖ ≤ (∏ j, (Fintype.card (X j) : ℝ)) * ((∏ j, I j) * R)) ∧
    (∀ a x y, ‖correction a x y‖ ≤
      (Fintype.card (∀ j, X j) : ℝ)^2 * (∏ j, I j) * R * (∏ j, Q j) + D) ∧
    (∀ a, (correction a).rank ≤ (corr a).rank + (
      ((terms a).map fun t => if t.2.isEmpty then
        Fintype.card (∀ j, Y j) - Fintype.card (∀ j, X j) else 0).sum +
      ((terms a).map fun t => (t.2.map cost).sum).sum)) ∧
    model = orbitSlice (fun a => main a + correction a) word left right := by
  intro cost main model hm
  have letters (l : L) (x y : ∀ j, X j) :
      entryApprox (∏ j, b j) ((∑ j, δ j) * ∏ j, b j)
        (piMatrix (U l) x y) (piMatrix (V l) x y) :=
    selected_product_error (fun j => U l j (x j) (y j)) (fun j => V l j (x j) (y j))
      b δ (fun j => h l j (x j) (y j)) Finset.univ
  have total (W : L → Matrix (∀ j, X j) (∀ j, X j) ℂ)
      (hW : ∀ l x y, ‖W l x y‖ ≤ ∏ j, b j) (a : S) (x y : ∀ j, X j) :
      ‖(station W (terms a) + corr a) x y‖ ≤ R := by
    rw [Matrix.add_apply]
    refine (norm_add_le _ _).trans ((add_le_add ?_ (hT a x y)).trans hR)
    exact (selected_station_norm W _ hB hW (terms a) x y).trans
      (mul_le_mul_of_nonneg_right (hs a) (zero_le_one.trans hB))
  have hu := total (fun l => piMatrix (U l)) (fun l x y => (letters l x y).1)
  have hv := total (fun l => piMatrix (V l)) (fun l x y => (letters l x y).2.1)
  choose i p hpi hI hQ hr using sel
  have hinv : piMatrix p * piMatrix i = 1 := by
    rw [piMatrix_mul]
    simp only [hpi, piMatrix_one]
  constructor
  · let e : (∀ j, Y j) ↪ ((Unit × (∀ j, Y j)) × Unit) :=
      ⟨fun y => (((),y),()), fun _ _ he => congrArg (fun z => z.1.2) he⟩
    refine ⟨{ X := ∀ j, X j
              H := Unit
              A := ∀ j, Y j
              I := Unit
              L := L
              S := S
              U := fun l => piMatrix (U l)
              V := fun l => piMatrix (V l)
              terms := terms
              corr := corr
              word := word
              out := out
              input := input
              actual := actual
              realization := rfl
              i := inclusion e * piMatrix i
              p := piMatrix p * (inclusion e).transpose
              hip := padded_retraction e _ _ hinv
              M := fun l y => Matrix.of fun _ _ => ∏ j, f l j (y j)
              B := ∏ j, b j
              R := R
              stationBudget := P
              C := C
              x := (∑ j, δ j) * ∏ j, b j
              y := 0
              z := 0
              loss := loss
              hB := hB
              hd := by simpa using mul_nonneg hd (zero_le_one.trans hB)
              hp := hp
              hc := hc
              h := ?_
              hu := hu
              hv := hv
              ho := ho
              hi := hi
              hs := hs
              hw := hw
              hcost := hcost
              hprec := by simpa only [add_zero] using hprec }⟩
    intro l x y
    simpa only [add_zero] using letters l x y
  · let changed := fun a => station (fun l => piMatrix (V l)) (terms a) + corr a
    obtain ⟨hl, hright⟩ := product_endpoint_bounds hI hQ ho hi
    obtain ⟨rank, _⟩ := product_chain i p hpi V f r (fun l j => hr j l) terms out input
    refine ⟨out * piMatrix p, piMatrix i * input,
      fun a => piMatrix i * changed a * piMatrix p - main a, hl, hright, ?_, ?_, ?_⟩
    · intro a
      exact correction_entry_bound _ _ _ _ (piMatrix_norm_le hI) (hv a)
        (piMatrix_norm_le hQ) (hm a)
    · intro a
      change (piMatrix i * (station (fun l => piMatrix (V l)) (terms a) + corr a) *
        piMatrix p - main a).rank ≤ _
      rw [Matrix.mul_add, Matrix.add_mul, add_comm, add_sub_assoc]
      refine (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add ?_ (rank a))
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    · have cancel (a : S) : main a + (piMatrix i * changed a * piMatrix p - main a) =
          piMatrix i * changed a * piMatrix p := by abel
      simp only [cancel]
      funext j
      have he := padded_chain _ _ hinv changed (word (sliceIndex s d j).1) out input
      exact congrArg (fun m : Matrix (ChainEnd s d) (ChainEnd s d) ℂ =>
        m (sliceIndex s d j).2.1 (sliceIndex s d j).2.2) he.symm

end Q484.Upper
