import Q484.MixedFull.ModelTransfer
import Q484.MixedFull.RightGrid
namespace Q484.Mixed
open Q484.Local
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

theorem model_of_lift (D E : ℝ) (target : Option ℝ) (power : ℕ) (K C : ℝ)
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
    (deleted : ℕ) (R : Matrix A₀ A₀ F)
    (hrank : ∀ r u, (((rightGrid perm (raw r u) U (lift r u)).map (MvPolynomial.eval x)).map τ -
      ((waveShear perm (raw r u)).map (MvPolynomial.eval x)).map τ).rank ≤
      deleted + (1-R).rank + 2*(1-U).rank)
    (bound : (deleted + (1-R).rank + 2*(1-U).rank) * ⌊smoothR m⌋₊^31 ≤
      a * Fintype.card A₀) :
    LocalModel D E target power (K + extra) C g direction τ q χ h₀ ζ
      (fun r u => (rightGrid perm (raw r u) U (lift r u)).map (MvPolynomial.eval x)) := by
  refine model_rank_transfer D E target power K C g direction τ q χ h₀ ζ _ _ extra model ?_
  intro r u
  exact (Nat.cast_le.mpr (hrank r u)).trans (box_rank_decay hs bound hk)

end Q484.Mixed
