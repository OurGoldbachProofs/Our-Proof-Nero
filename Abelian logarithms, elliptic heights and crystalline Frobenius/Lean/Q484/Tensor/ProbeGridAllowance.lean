import Q484.Tensor.ProbeAugmentedSelector
import Q484.Spectral.GridProbeAllowance
import Q484.Spectral.SweepCells

namespace Q484.Tensor
open Q484.Spectral Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

private theorem localNonempty {C K : Type} [Fintype C] [Fintype K] {l u : ℝ}
    (p : ↥(sweepProfiles C K l u)) (c : C) : (sweepLocalWords K (p.val c)).Nonempty := by
  obtain ⟨w,_,he⟩ := Finset.mem_image.mp p.property
  refine ⟨w c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩⟩
  rw [← he]
  rfl

theorem probeGridAllowance {r R : ℕ} {l u : ℝ} (p : GridProfile r R l u)
    (I : Set (Fin r)) [Fintype ↥I]
    (P : (Fin r → Fin R) → OrdinarySystem (Fin r))
    (Q : (Fin r → Fin R) → OrdinarySystem ↥I)
    (D B F : Fin r → Type) [∀ s, Fintype (D s)] [∀ s, Fintype (B s)] [∀ s, Fintype (F s)]
    (h : ∀ s, s ∉ I → Unique (D s)) (e : ∀ s, F s ≃ D s × B s)
    (V : (Fin r → Fin R) → Fin (R^3) → Fin 3 → (∀ s, D s) → ℂ)
    (T : (∀ s, B s) → ℂ) (hT : T ≠ 0)
    (U : (Fin r → Fin R) → Fin (R^3) → Fin 3 → (∀ s, F s) → ℂ)
    (hU : ∀ c i j x, U c i j x = V c i j (fun s => (e s (x s)).1) * T (fun s => (e s (x s)).2))
    (a t loss H : (Fin r → Fin R) → ℝ) (M A L W : ℝ)
    (hR : 0 < R) (hM : 0 ≤ M) (ha : M ≤ A) (hL : 0 ≤ L)
    (hd : ∀ c, 0 ≤ loss c) (hδ : ∀ c, loss c = W - H c)
    (hH : ∀ c, 0 ≤ H c) (ht : ∀ c, t c ∈ Set.Icc (0:ℝ) (L + loss c))
    (support : ∀ c (Y : ↥I → Type) [∀ i, Fintype (Y i)] (X : (∀ i, Y i) → ℂ),
      a c * (log ((P c).placed (fun i : ↥I => i.val) Y X) / log 2) =
        t c * (log ((Q c).value Y X) / log 2))
    (single : ∀ c k j, V c k j ≠ 0 →
      a c * (log ((P c).value D (V c k j)) / log 2) ≤
        if j = 0 then M + loss c else A + loss c)
    (hcost : ∀ c, a c * (log ((P c).value B T) / log 2) ≤ 3*H c) :
    ∑ c, sweepCellValue p P F U a c / R ≤ gridAllowance r R (M+3*W) (A-M) L l u 0 0 p := by
  refine gridProbeAllowance p loss H _ M A L W hR ha hL hd hδ ?_
  intro c
  have hw := localNonempty p c
  exact probeAugmentedSelector I (P c) (Q c) D h (V c) (p.val c) (a c) (t c)
    (L + loss c) (M + loss c) (A + loss c) (ht c).1 (ht c).2
    (add_nonneg hM (hd c)) (add_nonneg (hM.trans ha) (hd c)) hw
    (support c) (single c) B F e T hT (U c) (hU c) (H c) (hH c) (hcost c)

end
end Q484.Tensor

