import Q484.Upper.ShiftChart
import Q484.Upper.CouplingChart
import Q484.Smooth.PassiveTransport
import Q484.Smooth.PassiveLift
import Q484.Smooth.SpectatorLift
import Q484.Smooth.OrbitEquiv
import Q484.Smooth.GlobalBlocks

namespace Q484.Smooth
open Q484.Upper Q484.Compression
open scoped Kronecker
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {K X Y : Type} [Field K] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {k N : ℕ} [NeZero N] {τ : K →+* ℂ} {Z : Matrix X X K}
    {u : Fin k → ℤ} {r : ℕ} {ε : ℝ}

theorem shiftChart_fibre {L : Type} {C : Matrix X (Y × (Fin k → Fin N)) ℂ}
    (h : ShiftChart τ Z C u r ε) (D : Matrix (Y × (Fin k → Fin N)) X ℂ)
    (hdc : D * C = 1) (p : X → L) (q : Y × (Fin k → Fin N) → L)
    (hs : ∀ i j, C i j ≠ 0 → p i = q j) (y : Y) (a b : Fin k → Fin N) :
    q (y,a) = q (y,b) := by
  obtain ⟨i,hi⟩ : ∃ i, C i (y,a) ≠ 0 := by
    by_contra! hz
    have he := congrArg (fun M : Matrix _ _ ℂ => M (y,a) (y,a)) hdc
    simp [Matrix.mul_apply,hz] at he
  have hc : h.c (h.e i).1 y ≠ 0 := by
    intro hz
    rw [h.column] at hi
    simp [stationColumn,hz] at hi
  let a₀ : ↥h.S := ⟨0,h.hS _ (h.e i).2.property 0 (fun _ => Nat.zero_le _)⟩
  let i₀ := h.e.symm ((h.e i).1,a₀)
  have hn (x : Fin k → Fin N) : C i₀ (y,x) ≠ 0 := by
    rw [h.column]
    simp [stationColumn,i₀,a₀,hc,Complex.exp_ne_zero]
  exact (hs _ _ (hn a)).symm.trans (hs _ _ (hn b))

theorem globalShiftChart_fibre {Λ A I X₀ : Type} [DecidableEq Λ]
    (M : Matrix X₀ (A × I) ℂ) (f : X → Λ × X₀)
    (g : Y × (Fin k → Fin N) → A × (Λ × I))
    (h : ShiftChart τ Z ((globalBlocksC Λ M).submatrix f g) u r ε)
    (D : Matrix (Y × (Fin k → Fin N)) X ℂ)
    (hdc : D * (globalBlocksC Λ M).submatrix f g = 1)
    (y : Y) (a b : Fin k → Fin N) : (g (y,a)).2.1 = (g (y,b)).2.1 := by
  refine shiftChart_fibre h D hdc (fun i => (f i).1) (fun j => (g j).2.1) ?_ y a b
  intro i j hn
  by_contra hne
  simp [globalBlocksC,globalBlocksIndex,Matrix.blockDiagonal_apply,hne,Ne.symm hne] at hn

variable {σ Λ W : Type} [CharZero K] [Fintype σ] [DecidableEq σ]
    [Fintype Λ] [DecidableEq Λ] [Fintype W] [DecidableEq W]
    {full : Finset σ} {m L H : ℕ} {S : Finset (Finset (Fin k))}
    {q : ↥S → W → (↥full → Λ) → ℂ × (σ → ℂ)} {s : Finset (Fin k)}

theorem passiveCouplingChart_labels
    (e : X ≃ Fin H × (↥full → Fin m × Λ))
    (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card L)) ≃ Fin H)
    (U : Matrix (Fin H) (Fin H) ℂ)
    (D : Matrix (CouplingColumns full m L Λ W k N) X ℂ)
    (h : CouplingChart τ Z full m L
      (passiveTransport e (passiveEquiv (spectatorEquiv (orbitEquiv full m L Λ) W) idx) U)
      D S q s r ε)
    (a : RetainedBox full m L) (w : W) (x : Fin k → Fin N) :
    Subsingleton (↥full → Λ) := by
  letI := h.groupG
  letI := h.finR
  let zeroJet : h.R → JetIndex h.d h.J := fun _ => ⟨0,by simpa [jetDegree] using h.hj⟩
  let i := h.e.symm ((a,1),zeroJet)
  have he (l : ↥full → Λ) : (e i).2 = (orbitEquiv full m L Λ (a,l)).2 := by
    have hh := h.column (a,1) zeroJet (a,l,w,x)
    change U (e i).1 (idx (x,w,(orbitEquiv full m L Λ (a,l)).1)) *
      (1 : Matrix (↥full → Fin m × Λ) (↥full → Fin m × Λ) ℂ)
        (e i).2 (orbitEquiv full m L Λ (a,l)).2 =
      (1 : Matrix (RetainedBox full m L) (RetainedBox full m L) ℂ) a a *
      h.U 1 (l,w,x) * tensorJetColumn h.J (h.z (l,w,x)) zeroJet at hh
    by_contra hne
    rw [h.hU] at hh
    simp [Matrix.one_apply,hne,tensorJetColumn,multiJetColumn,jetCoeff,zeroJet] at hh
  constructor
  intro l l'
  funext j
  exact congrArg (fun f : ↥full → Fin m × Λ => (f j).2) ((he l).symm.trans (he l'))

end Q484.Smooth
