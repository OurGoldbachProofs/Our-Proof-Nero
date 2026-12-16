import Q484.MovingCompare.Compressed
import Q484.MovingCompare.ChainRoundSplit

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Q484.Smooth Q484.Compression Q484.Quant
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
attribute [local instance] LocalInput.finJ LocalInput.decJ LocalInput.finX LocalInput.decX
  LocalInput.finY LocalInput.decY

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {s d : ℕ}
    {base : Entry s d → K} {model : Entry s d → ℂ} {precision : ℝ}

def LocalInput.diagPart (v : LocalInput τ g base model precision) (a : v.S) :=
  station (fun l => Matrix.diagonal (fun y : ∀ j, v.Y j => ∏ j, v.f l j (y j)))
    ((v.terms a).map fun c => ((orbitEmbedding τ g).toRingHom c.1,c.2))

def LocalInput.correctionCost (v : LocalInput τ g base model precision) :=
  (Fintype.card (∀ j, v.X j) : ℝ)^2 * (∏ j, v.I j) * v.R * (∏ j, v.Q j) + v.D

structure LocalLayout (v : LocalInput τ g base model precision) (A ρ k : ℕ) (I H : Type)
    [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H] where
  e : (∀ j, v.Y j) ≃ RoundState A I H
  label : (Fin s → Fin 2) → ℕ → v.S
  word : ∀ w, v.word w = (List.range s).reverse.map (label w)
  bit : ∀ (j : Fin s) (w w' : Fin s → Fin 2), w j = w' j → label w j.val = label w' j.val
  c : v.S → Fin A → Matrix H H ℂ
  block : ∀ a, (v.diagPart a).submatrix e.symm e.symm = assignedBlocks (repeatedInput I (c a))
  hc : ∀ a i x y, ‖c a i x y‖ ≤ 2^k
  rank :
    let σ := (orbitEmbedding τ g).toRingHom
    let coeff := fun a => (v.terms a).map fun c => (σ c.1, c.2)
    let cost := fun l => ∑ j, v.r l j * ∏ j' ∈ Finset.univ.erase j, Fintype.card (v.Y j')
    ∀ a, ((v.corr a).map σ).rank + (
      ((coeff a).map fun t => if t.2.isEmpty then
        Fintype.card (∀ j, v.Y j) - Fintype.card (∀ j, v.X j) else 0).sum +
      ((coeff a).map fun t => (t.2.map cost).sum).sum) ≤ ρ
  left : (∏ j, (Fintype.card (v.X j) : ℝ)) * (v.R * ∏ j, v.Q j) ≤ 2^k
  right : (∏ j, (Fintype.card (v.X j) : ℝ)) * ((∏ j, v.I j) * v.R) ≤ 2^k
  pos : 0 ≤ v.correctionCost
  factor : (Fintype.card (RoundState A I H) : ℝ) * v.correctionCost ≤ 2^k
  total : v.D + v.correctionCost ≤ 2^k

variable {A ρ k : ℕ} {I H : Type} [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H]
    {v : LocalInput τ g base model precision}

theorem LocalLayout.factored (l : LocalLayout v A ρ k I H) :
    ∃ P : v.S → Matrix (RoundState A I H) (Fin ρ) ℂ,
    ∃ Q : v.S → Matrix (Fin ρ) (RoundState A I H) ℂ,
    ∃ X : Matrix (EndIndex s d) (RoundState A I H) ℂ,
    ∃ Y : Matrix (RoundState A I H) (EndIndex s d) ℂ,
    (∀ a i j, ‖P a i j‖ ≤ 2^k) ∧ (∀ a i j, ‖Q a i j‖ ≤ 2^k) ∧
    (∀ i j, ‖X i j‖ ≤ 2^k) ∧ (∀ i j, ‖Y i j‖ ≤ 2^k) ∧
    (∀ a i j, ‖(assignedBlocks (repeatedInput I (l.c a)) + P a * Q a) i j‖ ≤ 2^k) ∧
    model = roundChain (fun w j => assignedBlocks (repeatedInput I (l.c (l.label w j))) +
      P (l.label w j) * Q (l.label w j)) X Y := by
  obtain ⟨left,right,correction,hl,hr,hz,hrk,eq⟩ := v.compressed
  obtain ⟨P,Q,hP,hQ,hX,hY,hF,hT⟩ := chainRoundSplit l.e v.diagPart correction
    v.word left right l.label l.word l.c l.block hl hr l.pos hz
    (fun a => (hrk a).trans (l.rank a)) v.realization.2.1
  exact ⟨P,Q,_,_,fun a i j => (hP a i j).trans (one_le_pow₀ (by norm_num)),
    fun a i j => (hQ a i j).trans l.factor,fun i j => (hX i j).trans l.left,
    fun i j => (hY i j).trans l.right,fun a i j => (hF a i j).trans l.total,eq.trans hT⟩

end
end Q484.MovingCompare
