import Q484.Smooth.GlobalShiftLift
import Q484.Smooth.GlobalShiftIdeal
import Q484.Smooth.GlobalShiftRankBudget
import Q484.Smooth.GlobalShiftError

namespace Q484.Smooth
open Q484.Corners Q484.Compression
set_option maxHeartbeats 5400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
variable {α β G K : Type} [Group G] [Fintype G] [DecidableEq G] [Field K]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {d N k : ℕ} [NeZero N]

theorem globalShift_actual
    (τ : K →+* ℂ) (J : ℕ)
    (χ : α × β → G → G →* Kˣ) (q : α × β → G → Fin d → ZMod N)
    (hq : ∀ r, Function.Bijective (q r)) (M : α × β → Matrix (Fin d) (Fin d) ℂ)
    (e : Fin k ≃ α × β × Fin d) (b : Fin k → ℤ)
    {Λ Λ₀ : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Λ₀] [DecidableEq Λ₀]
    (p : Λ₀ ≃ Λ) (T : Type) [Fintype T] [DecidableEq T]
    (hqmul : ∀ r a c, q r (a * c) = q r a + q r c)
    (hχ : ∀ r a c, χ r (a * c) = χ r a * χ r c)
    (C D : Matrix T T ℂ) (h : C * D = 1)
    (Z : α × β → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (r side bad : ℕ) (hbad : bad * r ^ 8 ≤ Fintype.card G)
    (hr : 4 * r^3 * Fintype.card (α × β) ≤ r^8)
    (hs : side ≤ N) (hb : 2 * r^3 * (5 * ∑ i, (b i).natAbs) ≤ side)
    {B ε δ : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hδ : (Fintype.card (α × β) : ℝ) * ε * (B + ε)^(Fintype.card (α × β) - 1) ≤ δ) :
    let P := globalShiftIdeal τ J χ q hq M e b
    let X := Λ₀ × ((T × (α × β → G)) × (α × β → JetIndex d J))
    let f := p.prodCongr (Equiv.refl ((T × (α × β → G)) × (α × β → JetIndex d J)))
    let U := (globalBlocksC Λ (multiJointC T (fun a => simplexSampleU τ (χ a) J (M a) (q a)))).submatrix f id
    (∀ a i j, ‖P a i j‖ ≤ B) →
    (∀ a, ∃ L E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      (Z a).map τ = P a + L + E ∧ L.rank ≤ bad * (jetIndices d J).card ∧ ∀ i j, ‖E i j‖ ≤ ε) →
    ∀ R : Matrix (T × Λ × (α × β → JetIndex d J × G)) X ℂ, U * R = 1 → R * U = 1 →
    let F := Equiv.prodCongr (Equiv.refl Λ) (jetBoxEquiv q hq e J)
    let V := (U * Matrix.blockDiagonal (fun _ : Λ × (α × β → JetIndex d J × G) => C)).submatrix id (Prod.map id F)
    let A := (Matrix.blockDiagonal (fun _ : Λ × (α × β → JetIndex d J × G) => D) * R).submatrix (Prod.map id F) id
    ∃ o : (α × β → JetIndex d J) → Fin k → ℤ, Function.Injective (boxPosition (N := N) o) ∧
      2 * r^3 * (5 * ∑ i, (b i).natAbs) ≤ side ∧
      ∃ L E : Matrix X X ℂ,
        (globalBlocks (fun _ : Λ₀ => globalShiftJointField T Z)).map τ -
          V * registerShift T (registerShift Λ (globalMatrix N o (-b) 1)) * A = L + E ∧
        2 * r^3 * L.rank ≤ Fintype.card X ∧ ∀ i j, ‖E i j‖ ≤ δ := by
  intro P X f U hP hZ R hUR hRU
  obtain ⟨L,E,he,hl,hE⟩ := globalShift_lift Λ₀ T τ Z P hB hε hP hZ
  have hw := globalShift_rank_budget Λ₀ T (α × β) G d J r bad hbad hr
  exact globalShift_subbox_error q hq e J U R C D h b hUR hRU _ _ L E he
    (fun i j => (hE i j).trans hδ)
    (globalShiftIdeal_relabel τ J χ q hq M e b p T hqmul hχ) r side
    ((Nat.mul_le_mul_left _ hl).trans hw) hs hb

end Q484.Smooth

