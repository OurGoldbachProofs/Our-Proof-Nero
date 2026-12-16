import Q484.MixedFull.ModelTransfer
import Q484.MixedFull.RightGrid
import Q484.General.NodeFactorRank

namespace Q484.Mixed
open Q484.CompareFull Q484.Tensor Q484.Local
open scoped Classical
set_option maxHeartbeats 2000000

theorem corrected_frequency {X F : Type} [Fintype X] [DecidableEq X] [Field F]
    (τ : F →+* ℂ) (A U : Matrix X X F) (ideal : Matrix X X ℂ)
    (bad : ℕ) (ε : ℝ)
    (h : ∃ L E : Matrix X X ℂ, A.map τ = ideal + L + E ∧
      L.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε) :
    ∃ L E : Matrix X X ℂ, (A * U).map τ = ideal + L + E ∧
      L.rank ≤ bad + (1-U).rank ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  obtain ⟨L,E,eq,rank,small⟩ := h
  refine ⟨L + ((A * U).map τ - A.map τ),E,?_,
    (rankSumBound _ _).trans (Nat.add_le_add rank (right_loss τ A U)),small⟩
  rw [eq]
  abel

open Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
variable {F G : Type} [Field F] [Group G] [Fintype G] [DecidableEq G]
variable {k d m : ℕ} [NeZero (m^k)]
local notation "β" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin k × β)
local notation "A₀" => (JetIndex d (jetOrder m) × G)
local notation "I₀" => (JetIndex d (jetOrder m) × (Fin d → Fin (m^k)))

theorem model_node_correction (D E : ℝ) (target : Option ℝ) (power : ℕ) (K C : ℝ)
    (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (direction : (Fin k → Fin d) → ℂ) (τ : F →+* ℂ)
    (q : R₀ → G → Fin d → ZMod (m^k)) (χ : R₀ → G → G →* Fˣ)
    (h₀ : (Fin k → Fin d) → F) (ζ : F)
    {Vars : Type} (perm : Equiv.Perm A₀)
    (raw : R₀ → BoundedFrequency d m → Matrix A₀ A₀ (MvPolynomial Vars F))
    (U : Matrix A₀ A₀ F) (lift : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F)
    (x : Vars → F) (a : ℕ) (extra : ℝ)
    (model : LocalModel D E target power K C g direction τ q χ h₀ ζ
      (fun r u => (waveShear perm (raw r u)).map (MvPolynomial.eval x)))
    (hs : 1 ≤ smoothR m) (hk : (2:ℝ)^30*a ≤ extra)
    (bound : ∀ r u, ((1-U).rank + (lift r u).rank) * ⌊smoothR m⌋₊^31 ≤
      a * Fintype.card A₀) :
    LocalModel D E target power (K + extra) C g direction τ q χ h₀ ζ
      (fun r u => (rightGrid perm (raw r u) U (lift r u)).map (MvPolynomial.eval x)) := by
  refine model_rank_transfer D E target power K C g direction τ q χ h₀ ζ _ _ extra model ?_
  intro r u
  exact (Nat.cast_le.mpr (Q484.General.node_factor_rank_shear τ x perm (raw r u) U (lift r u))).trans
    (box_rank_decay hs (bound r u) hk)

end Q484.Mixed
