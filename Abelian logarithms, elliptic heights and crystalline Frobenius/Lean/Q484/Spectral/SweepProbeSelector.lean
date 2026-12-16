import Q484.Spectral.SweepCellSelector
import Q484.Spectral.SweepProbeCount

namespace Q484.Spectral
open Finset Real
open scoped Classical

variable {S I : Type} [Fintype S] [Fintype I] [DecidableEq I]
    (P : OrdinarySystem S) (D : S → Type) [∀ s, Fintype (D s)]
    (V : I → Fin 3 → (∀ s, D s) → ℂ)

theorem sweepProbeSelector_bound (W : Finset (I → Fin 3))
    (p : Fin 3 → Fin (Fintype.card I + 1)) (a L M A δ : ℝ)
    (ha : 0 ≤ a) (hL : a ≤ L + δ) (hδ : 0 ≤ δ)
    (hw : ∀ x ∈ W, ∀ j, (univ.filter fun i => x i = j).card = (p j).val)
    (single : ∀ i j, V i j ≠ 0 →
      a * (log (P.value D (V i j)) / log 2) ≤ if j = 0 then M + δ else A + δ)
    (hn : ∑ x ∈ W, sweepCellTensor D V x ≠ 0)
    (count : (p 0).val + (p 1).val + (p 2).val = Fintype.card I)
    (size : log (W.card : ℝ) / log 2 ≤ 2 * (Fintype.card I : ℝ)) :
    a * (log (P.value (fun s => I → D s) (∑ x ∈ W, sweepCellTensor D V x)) / log 2) -
      3 * (Fintype.card I : ℝ) * δ - (Fintype.card I : ℝ) * M ≤
      ((p 1).val + (p 2).val : ℝ) * (A - M) + L * (log (W.card : ℝ) / log 2) := by
  have h := sweepCellSelector P D V W p a (L+δ) (M+δ) (A+δ) ha hL hw single hn
  have hc : ((p 0).val : ℝ) + (p 1).val + (p 2).val = Fintype.card I := by
    exact_mod_cast count
  linarith only [h, congrArg (fun x : ℝ => x * (M + δ)) hc,
    mul_le_mul_of_nonneg_right size hδ]

theorem sweepProbeSelector_profile {C : Type} [Fintype C] {l u : ℝ}
    (p : ↥(sweepProfiles C I l u)) (c : C) (a L M A δ : ℝ)
    (ha : 0 ≤ a) (hL : a ≤ L + δ) (hδ : 0 ≤ δ)
    (single : ∀ i j, V i j ≠ 0 →
      a * (log (P.value D (V i j)) / log 2) ≤ if j = 0 then M + δ else A + δ)
    (hn : ∑ x ∈ sweepLocalWords I (p.val c), sweepCellTensor D V x ≠ 0) :
    a * (log (P.value (fun s => I → D s)
      (∑ x ∈ sweepLocalWords I (p.val c), sweepCellTensor D V x)) / log 2) -
      3 * (Fintype.card I : ℝ) * δ - (Fintype.card I : ℝ) * M ≤
      ((p.val c 1).val + (p.val c 2).val : ℝ) * (A - M) +
        L * (log (sweepLocalWords I (p.val c)).card / log 2) :=
  sweepProbeSelector_bound P D V _ (p.val c) a L M A δ ha hL hδ
    (fun _ hx => (mem_filter.mp hx).2) single hn (sweepProbeCount p c) (sweepProbeLog p c).2

end Q484.Spectral
