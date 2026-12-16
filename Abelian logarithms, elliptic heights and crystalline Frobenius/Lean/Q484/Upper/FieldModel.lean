import Q484.Upper.FieldSlice
import Q484.Upper.SelectedChain

namespace Q484.Upper
open Q484.Smooth Q484.Compression Q484.Quant

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

/-- The letters returned by shiftedFull are full square matrices. Neither
a factorization of these matrices nor a second realization of the base
array is required. The post-perturbation basis may depend on g. -/
noncomputable def fieldModel {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra F K] [IsScalarTower ℚ F K]
    {s d : ℕ} {L S X H A I : Type} [Fintype X] [DecidableEq X]
    [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I]
    (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K)
    (letters : L → Matrix X X K) (terms : S → List (K × List L))
    (corr : S → Matrix X X K) (word : (Fin s → Fin 2) → List S)
    (out : Matrix (ChainEnd s d) X K) (input : Matrix X (ChainEnd s d) K)
    (V : L → Matrix X X ℂ)
    (i : Matrix ((H × A) × I) X ℂ) (p : Matrix X ((H × A) × I) ℂ)
    (hip : p * i = 1) (M : L → A → Matrix H H ℂ)
    (B R P C T x y z loss precision : ℝ)
    (hB : 1 ≤ B) (hd : 0 ≤ x+y+z) (hp : 0 ≤ P) (hc : 0 ≤ C)
    (h : ∀ l a b, entryApprox B (x+y+z) (orbitEmbedding τ g (letters l a b)) (V l a b))
    (hT : ∀ a j k, ‖orbitEmbedding τ g (corr a j k)‖ ≤ T)
    (hR : P * B + T ≤ R)
    (ho : ∀ a b, ‖orbitEmbedding τ g (out a b)‖ ≤ R)
    (hi : ∀ a b, ‖orbitEmbedding τ g (input a b)‖ ≤ R)
    (hs : ∀ a, stationCost (Fintype.card X) B
      ((terms a).map fun c => (orbitEmbedding τ g c.1, c.2)) ≤ P)
    (hw : ∀ w, (Fintype.card X : ℝ) * R *
      ((Fintype.card X : ℝ) ^ (word w).length * ((word w).length + 1 : ℕ) *
        R ^ (word w).length) * P ≤ C)
    (hcost : (Fintype.card (Entry s d) : ℝ) * C ≤ (2 : ℝ) ^ loss)
    (hprec : (x+y+z) * (2 : ℝ)^loss ≤ (2 : ℝ)^(-precision)) :
    let σ := (orbitEmbedding τ g).toRingHom
    let coeff := fun a => (terms a).map fun c => (σ c.1, c.2)
    let model := orbitSlice (fun a => station V (coeff a) + (corr a).map σ)
      word (out.map σ) (input.map σ)
    ChainData τ g (fieldArray letters terms corr word out input) model precision := by
  intro σ coeff model
  have bound (W : L → Matrix X X ℂ) (hW : ∀ l j k, ‖W l j k‖ ≤ B)
      (a : S) (j k : X) :
      ‖(station W (coeff a) + (corr a).map σ) j k‖ ≤ R := by
    rw [Matrix.add_apply]
    refine (norm_add_le _ _).trans ((add_le_add ?_ (hT a j k)).trans hR)
    exact (selected_station_norm W B hB hW (coeff a) j k).trans
      (mul_le_mul_of_nonneg_right (hs a) (zero_le_one.trans hB))
  exact {
    X := X
    H := H
    A := A
    I := I
    L := L
    S := S
    U := fun l => (letters l).map σ
    V := V
    terms := coeff
    corr := fun a => (corr a).map σ
    word := word
    out := out.map σ
    input := input.map σ
    actual := fieldArray_map σ letters terms corr word out input
    realization := rfl
    i := i
    p := p
    hip := hip
    M := M
    B := B
    R := R
    stationBudget := P
    C := C
    x := x
    y := y
    z := z
    loss := loss
    hB := hB
    hd := hd
    hp := hp
    hc := hc
    h := h
    hu := bound (fun l => (letters l).map σ) (fun l j k => (h l j k).1)
    hv := bound V (fun l j k => (h l j k).2.1)
    ho := ho
    hi := hi
    hs := hs
    hw := hw
    hcost := hcost
    hprec := hprec }

end Q484.Upper
