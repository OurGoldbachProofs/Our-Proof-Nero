import Q484.Upper.ChainData
import Q484.Compression.BoundedSelection
import Q484.Compression.Embedding

namespace Q484.Upper
open Q484.Smooth Q484.Compression Q484.Quant

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable {J L S : Type} [Fintype J] [DecidableEq J]
  {X Y : J → Type} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
  [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]

omit [Fintype J] in
theorem selected_product_error (f g : J → ℂ) (b δ : J → ℝ)
    (h : ∀ j, entryApprox (b j) (δ j * b j) (f j) (g j)) (t : Finset J) :
    entryApprox (∏ j ∈ t, b j) ((∑ j ∈ t, δ j) * ∏ j ∈ t, b j)
      (∏ j ∈ t, f j) (∏ j ∈ t, g j) := by
  induction t using Finset.induction_on with
  | empty => simp [entryApprox]
  | @insert j t hj ih =>
    simp only [Finset.prod_insert hj, Finset.sum_insert hj]
    convert (h j).mul ih using 1 <;> ring

theorem selected_station_norm {Z : Type} [Fintype Z] [DecidableEq Z]
    (U : L → Matrix Z Z ℂ) (B : ℝ) (hB : 1 ≤ B)
    (h : ∀ l x y, ‖U l x y‖ ≤ B)
    (t : List (ℂ × List L)) (x y : Z) :
    ‖station U t x y‖ ≤ stationCost (Fintype.card Z) B t * B := by
  have h0 := zero_le_one.trans hB
  have endpoint (a b : Z) :
      entryApprox B 0 ((1 : Matrix Z Z ℂ) a b) ((1 : Matrix Z Z ℂ) a b) := by
    by_cases hab : a = b
    · simp [entryApprox, Matrix.one_apply, hab, hB]
    · simp [entryApprox, Matrix.one_apply, hab, h0]
  have word (w : List L) :
      ‖(w.map U).prod x y‖ ≤ (Fintype.card Z : ℝ)^w.length *
        (w.length + 1 : ℕ) * B^w.length * B := by
    have hh : List.Forall₂ (fun A D : Matrix Z Z ℂ =>
        ∀ a b, entryApprox B 0 (A a b) (D a b)) (w.map U) (w.map U) := by
      induction w with
      | nil => exact .nil
      | cons l w ih => exact .cons (fun a b => ⟨h l a b,h l a b,by simp⟩) ih
    have hb := (roundedChain _ _ 1 1 B 0 hh endpoint x y).1
    simp only [Matrix.mul_one, List.length_map, pow_succ, ← mul_assoc] at hb
    refine hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (pow_nonneg h0 _)) h0)
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.succ_pos w.length)
  rw [← stationCost_mul]
  unfold station
  induction t with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (word a.2) (norm_nonneg _)

/-- Take the norm error in the original product basis. Only the changed
letters V go through the selection, which preserves their whole array. -/
theorem selectedChain {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {s d : ℕ}
    (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K) (base : Entry s d → K)
    (U V : L → ∀ j, Matrix (X j) (X j) ℂ)
    (terms : S → List (ℂ × List L)) (word : (Fin s → Fin 2) → List S)
    (out : Matrix (ChainEnd s d) (∀ j, X j) ℂ)
    (input : Matrix (∀ j, X j) (ChainEnd s d) ℂ)
    (actual : ∀ k, orbitEmbedding τ g (base k) =
      orbitSlice (fun a => station (fun l => piMatrix (U l)) (terms a)) word out input k)
    (b δ : J → ℝ) (R P C loss precision : ℝ)
    (hB : 1 ≤ ∏ j, b j) (hd : 0 ≤ ∑ j, δ j) (hp : 0 ≤ P) (hc : 0 ≤ C)
    (h : ∀ l j x y, entryApprox (b j) (δ j * b j) (U l j x y) (V l j x y))
    (hR : P * (∏ j, b j) ≤ R)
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
    let model := orbitSlice (fun a => station (fun l => piMatrix (V l)) (terms a))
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
    (∀ a, (correction a).rank ≤
      ((terms a).map fun t => if t.2.isEmpty then
        Fintype.card (∀ j, Y j) - Fintype.card (∀ j, X j) else 0).sum +
      ((terms a).map fun t => (t.2.map cost).sum).sum) ∧
    model = orbitSlice (fun a => main a + correction a) word left right := by
  intro cost main model hm
  have letters (l : L) (x y : ∀ j, X j) :
      entryApprox (∏ j, b j) ((∑ j, δ j) * ∏ j, b j)
        (piMatrix (U l) x y) (piMatrix (V l) x y) :=
    selected_product_error (fun j => U l j (x j) (y j)) (fun j => V l j (x j) (y j))
      b δ (fun j => h l j (x j) (y j)) Finset.univ
  have budget (a : S) := (mul_le_mul_of_nonneg_right (hs a) (zero_le_one.trans hB)).trans hR
  have hu (a : S) (x y : ∀ j, X j) :=
    (selected_station_norm (fun l => piMatrix (U l)) _ hB
      (fun l x y => (letters l x y).1) (terms a) x y).trans (budget a)
  have hv (a : S) (x y : ∀ j, X j) :=
    (selected_station_norm (fun l => piMatrix (V l)) _ hB
      (fun l x y => (letters l x y).2.1) (terms a) x y).trans (budget a)
  constructor
  · choose i p hpi _hi _hp _hr using sel
    have hinv : piMatrix p * piMatrix i = 1 := by
      rw [piMatrix_mul]
      simp only [hpi, piMatrix_one]
    let e : (∀ j, Y j) ↪ ((Unit × (∀ j, Y j)) × Unit) :=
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
              corr := fun _ => 0
              word := word
              out := out
              input := input
              actual := by simpa only [add_zero] using actual
              realization := by simp only [model, add_zero]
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
              hu := by simpa only [add_zero] using hu
              hv := by simpa only [add_zero] using hv
              ho := ho
              hi := hi
              hs := hs
              hw := hw
              hcost := hcost
              hprec := by simpa only [add_zero] using hprec }⟩
    intro l x y
    simpa only [add_zero] using letters l x y
  · obtain ⟨left,right,corr,hl,hr,hn,hk,he⟩ :=
      bounded_select_chain V f r I Q R R R D sel terms out input ho hi hv hm
    refine ⟨left,right,corr,hl,hr,hn,hk,?_⟩
    funext j
    exact congrArg (fun m : Matrix (ChainEnd s d) (ChainEnd s d) ℂ =>
      m (sliceIndex s d j).2.1 (sliceIndex s d j).2.2) (he (word (sliceIndex s d j).1)).symm

end Q484.Upper
