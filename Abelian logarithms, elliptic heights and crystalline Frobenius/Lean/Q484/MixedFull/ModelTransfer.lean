import Q484.Tensor.Rank
import Q484.Local.WholeRank
import Q484.MixedFull.BoxRank
import Q484.MixedFull.RestoreBox
import Q484.CompareFull.LocalModel

namespace Q484.Mixed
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

theorem model_rank_transfer (D E : ℝ) (target : Option ℝ) (power : ℕ) (K C : ℝ)
    (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (direction : (Fin k → Fin d) → ℂ) (τ : F →+* ℂ)
    (q : R₀ → G → Fin d → ZMod (m^k)) (χ : R₀ → G → G →* Fˣ)
    (h₀ : (Fin k → Fin d) → F) (ζ : F)
    (left : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F)
    (other : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F)
    (extra : ℝ)
    (model : LocalModel D E target power K C g direction τ q χ h₀ ζ left)
    (bound : ∀ r u, (((other r u).map τ - (left r u).map τ).rank : ℝ) ≤
      extra * ((smoothR m)^30)⁻¹ * Fintype.card A₀) :
    LocalModel D E target power (K + extra) C g direction τ q χ h₀ ζ other := by
  obtain ⟨κ,M,V,B,Cell,cell,mat,hζ,hDM,hem,hdir,hM,hV,hB,hside,hdiam,hcell,hmat,hleft⟩ := model
  refine ⟨κ,M,V,B,Cell,cell,mat,hζ,hDM,hem,hdir,hM,hV,hB,hside,hdiam,hcell,hmat,?_⟩
  intro r u U W
  obtain ⟨L,err,eq,rank,small⟩ := hleft r u
  let Z := (other r u).map τ - (left r u).map τ
  refine ⟨L + Z,err,?_,?_,small⟩
  · change (left r u).map τ - U * mat r u * W = L + err at eq
    unfold Z
    rw [add_right_comm, ← eq]
    abel
  · have hle : ((L+Z).rank : ℝ) ≤ (L.rank : ℝ) + Z.rank := by
      exact_mod_cast rankSumBound L Z
    rw [add_mul,add_mul]
    exact hle.trans (add_le_add rank (bound r u))


theorem right_loss {X : Type} [Fintype X] [DecidableEq X]
    (τ : F →+* ℂ) (A U : Matrix X X F) :
    ((A * U).map τ - A.map τ).rank ≤ (1 - U).rank := by
  have eq : (A * U).map τ - A.map τ = ((-A) * (1 - U)).map τ := by
    rw [neg_mul, mul_sub, mul_one]
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.neg_apply, map_neg, map_sub]
    abel
  rw [eq]
  exact (Q484.Local.wave_rank_scalar τ _).trans (Matrix.rank_mul_le_right _ _)

theorem model_right_correction (D E : ℝ) (target : Option ℝ) (power : ℕ) (K C : ℝ)
    (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (direction : (Fin k → Fin d) → ℂ) (τ : F →+* ℂ)
    (q : R₀ → G → Fin d → ZMod (m^k)) (χ : R₀ → G → G →* Fˣ)
    (h₀ : (Fin k → Fin d) → F) (ζ : F)
    (left : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F)
    (U : Matrix A₀ A₀ F) (a : ℕ) (extra : ℝ)
    (model : LocalModel D E target power K C g direction τ q χ h₀ ζ left)
    (hs : 1 ≤ smoothR m) (hk : (2:ℝ)^30*a ≤ extra)
    (bound : (1-U).rank * ⌊smoothR m⌋₊^31 ≤ a * Fintype.card A₀) :
    LocalModel D E target power (K + extra) C g direction τ q χ h₀ ζ
      (fun r u => left r u * U) := by
  exact model_rank_transfer D E target power K C g direction τ q χ h₀ ζ left _ extra model
    (fun r u => (Nat.cast_le.mpr (right_loss τ (left r u) U)).trans
      (box_rank_decay hs bound hk))

end Q484.Mixed
