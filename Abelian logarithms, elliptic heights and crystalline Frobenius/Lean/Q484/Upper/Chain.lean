import Q484.Compression.ChainOutput
import Q484.Compression.Assembly
import Q484.Compression.Embedding
import Q484.Compression.Projection
import Q484.Upper.PowerApprox
import Q484.Quant.Galois

namespace Q484.Upper
open Q484.Smooth Q484.Compression Q484.Tensor Q484.Spectral Q484.Quant

abbrev ChainEnd (s d : ℕ) := (Fin s → Fin 2) × Fin d

/-- Slot 1 is the input column, slot 2 the output row. -/
def sliceIndex (s d : ℕ) :
    Entry s d ≃ ((Fin s → Fin 2) × ChainEnd s d × ChainEnd s d) where
  toFun j := (j.1 0, (j.1 2, j.2 1), (j.1 1, j.2 0))
  invFun a := (![a.1, a.2.2.1, a.2.1.1], ![a.2.2.2, a.2.1.2])
  left_inv := by
    intro j
    apply Prod.ext
    · funext k
      fin_cases k <;> rfl
    · funext k
      fin_cases k <;> rfl
  right_inv := by intro a; rfl

variable {s d : ℕ} {X H A I L S : Type}
  [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
  [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]

noncomputable def orbitSlice (B : S → Matrix X X ℂ)
    (word : (Fin s → Fin 2) → List S)
    (out : Matrix (ChainEnd s d) X ℂ) (input : Matrix X (ChainEnd s d) ℂ) :
    Entry s d → ℂ := slice B word out input ∘ sliceIndex s d

/-- The state labelling may change with the embedding. The two exterior
indices stay fixed while every internal station is conjugated. -/
theorem orbitSlice_relabel {Y : Type} [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y) (B : S → Matrix X X ℂ)
    (word : (Fin s → Fin 2) → List S)
    (out : Matrix (ChainEnd s d) X ℂ) (input : Matrix X (ChainEnd s d) ℂ) :
    let i := inclusion e.toEmbedding
    orbitSlice (fun a => i * B a * i.transpose) word (out * i.transpose) (i * input) =
      orbitSlice B word out input := by
  intro i
  funext j
  have eq := padded_chain i i.transpose (retract_inclusion e.toEmbedding) B
    (word (sliceIndex s d j).1) out input
  exact congrArg (fun m : Matrix (ChainEnd s d) (ChainEnd s d) ℂ =>
    m (sliceIndex s d j).2.1 (sliceIndex s d j).2.2) eq

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
/-- Fix one conjugate. The approximating array used for the norm
estimate is exactly the contraction of the repeated blocks. -/
theorem orbit_chain {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K]
    (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K) (base : Entry s d → K)
    (U V : L → Matrix X X ℂ) (terms : S → List (ℂ × List L))
    (corr : S → Matrix X X ℂ) (word : (Fin s → Fin 2) → List S)
    (out : Matrix (ChainEnd s d) X ℂ) (input : Matrix X (ChainEnd s d) ℂ)
    (actual : ∀ j, orbitEmbedding τ g (base j) =
      orbitSlice (fun a => station U (terms a) + corr a) word out input j)
    (i : Matrix ((H × A) × I) X ℂ) (p : Matrix X ((H × A) × I) ℂ) (hip : p * i = 1)
    (M : L → A → Matrix H H ℂ)
    (B R P C x y z loss precision : ℝ)
    (hB : 1 ≤ B) (hd : 0 ≤ x+y+z) (hp : 0 ≤ P) (hc : 0 ≤ C)
    (h : ∀ l a b, entryApprox B (x+y+z) (U l a b) (V l a b))
    (hu : ∀ a j k, ‖(station U (terms a) + corr a) j k‖ ≤ R)
    (hv : ∀ a j k, ‖(station V (terms a) + corr a) j k‖ ≤ R)
    (ho : ∀ a b, ‖out a b‖ ≤ R) (hi : ∀ a b, ‖input a b‖ ≤ R)
    (hs : ∀ a, stationCost (Fintype.card X) B (terms a) ≤ P)
    (hw : ∀ w, (Fintype.card X : ℝ) * R *
      ((Fintype.card X : ℝ) ^ (word w).length * ((word w).length + 1 : ℕ) *
        R ^ (word w).length) * P ≤ C)
    (hcost : (Fintype.card (Entry s d) : ℝ) * C ≤ (2 : ℝ) ^ loss)
    (hprec : (x+y+z) * (2 : ℝ)^loss ≤ (2 : ℝ)^(-precision)) :
    let model := orbitSlice (fun a => station V (terms a) + corr a) word out input
    arrayNorm ((fun j => orbitEmbedding τ g (base j)) - model) ≤ (2 : ℝ)^(-precision) ∧
    ∃ D : S → Matrix ((H × A) × I) ((H × A) × I) ℂ,
      (∀ a, (D a).rank ≤ (corr a).rank +
        (((terms a).map fun t => if t.2.isEmpty then
          Fintype.card ((H × A) × I) - Fintype.card X else 0).sum +
          ((terms a).map fun t => (t.2.map fun l =>
            (i * V l * p - repeatedBlock I (Matrix.blockDiagonal (M l))).rank).sum).sum)) ∧
      model = orbitSlice (fun a => repeatedBlock I (Matrix.blockDiagonal
        (fun b => station (fun l => M l b) (terms a))) + D a) word (out * p) (i * input) := by
  intro model
  constructor
  · rw [Fintype.card_congr (sliceIndex s d)] at hcost
    have h₀ := chain_output U V terms corr word out input B R P C x y z loss
      hB hd hp hc h hu hv ho hi hs hw hcost
    rw [funext actual]
    change arrayNorm ((slice (fun a => station U (terms a) + corr a) word out input -
      slice (fun a => station V (terms a) + corr a) word out input) ∘ sliceIndex s d) ≤ _
    rw [arrayNorm_comp_equiv]
    exact h₀.trans hprec
  · obtain ⟨D, hr, he⟩ := compress_chain i p hip V M terms corr out input
    rw [rank_projection_sub_one i p hip] at hr
    refine ⟨D, hr, ?_⟩
    funext j
    simp only [model, orbitSlice, Function.comp_apply, slice, he]

end Q484.Upper
