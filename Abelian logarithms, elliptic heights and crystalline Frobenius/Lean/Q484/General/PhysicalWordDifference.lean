import Q484.General.PhysicalLetterDifference
import Q484.General.DeletedRaw
import Q484.General.JointRankCost

namespace Q484.General
open Q484.Upper Q484.Smooth Q484.Compression Q484.Corners Q484.Local
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

theorem physical_word_difference {α β σ K G Ξ F : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]
    [Fintype σ] [DecidableEq σ] [Field K] [NumberField K] [Field F]
    [Group G] [Fintype G] [DecidableEq G] {d N k : ℕ} [NeZero N]
    (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (full : Finset σ) (m J J₀ : ℕ) (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (s : Ξ → ℤ)
    (Z₀ : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (w : ↥(allSelections α (β × Fin d)) → σ → K)
    (χ : α × β → G → G →* Kˣ) (ζ : K) (Q : α × β → G → Fin d → ZMod N)
    (τ : K →+* ℂ) (ρ : K →+* F) (bad : Finset G) {u b : ℕ}
    (hbad : bad.card * u ≤ Fintype.card G * b) :
    let A := letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q
    let B := letterBlocks P₀ full m J J₀ letter s (fun i => deleteRaw bad (Z₀ i)) w χ ζ Q
    let X := Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))
    ∀ (corr : Matrix X X K) (word : List Ξ),
      (((word.map (fun i => A i * corr)).prod).map ρ -
        (word.map (fun i => (B i).map ρ)).prod).rank * u ≤
      word.length * (Fintype.card X * (Fintype.card (α × β) * b) + (1 - corr).rank * u) := by
  intro A B X corr word
  let r := bad.card * Fintype.card (JetIndex d J₀)
  let cost := Fintype.card (Subtype P₀) * (Fintype.card (RetainedBox full m J) *
    (Fintype.card (α × β) * r * Fintype.card (JetIndex d J₀ × G) ^ (Fintype.card (α × β) - 1)))
  have h (l : Ξ) : ((A l * corr).map ρ - (B l).map ρ).rank ≤ cost + (1 - corr).rank := by
    refine (physical_letter_difference P₀ full m J J₀ letter s Z₀ w χ ζ Q τ ρ
      (fun i => deleteRaw bad (Z₀ i)) (fun i => deleteRaw_rank bad (Z₀ i)) l corr).trans ?_
    apply Nat.add_le_add_right
    cases letter l
    · exact le_rfl
    · exact Nat.zero_le _
  have hc : cost * u ≤ Fintype.card X * (Fintype.card (α × β) * b) :=
    joint_rank_cost (Subtype P₀) (RetainedBox full m J) (α × β) G d J₀ hbad
  have hsum (l : List Ξ) : (l.map fun _ => cost + (1 - corr).rank).sum =
      l.length * (cost + (1 - corr).rank) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul, add_comm]
  have hr := wordUnused (K := fun _ : Unit => F) (fun _ : Unit => ρ)
    (fun _ : Unit => (word.map (fun i => A i * corr)).prod)
    (fun _ _ => (word.map (fun i => (B i).map ρ)).prod)
    (fun _ => word) (fun i => A i * corr) (fun _ i => (B i).map ρ)
    (fun _ => cost + (1 - corr).rank) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => h) (unused := word.length * (cost + (1 - corr).rank))
    (fun _ => (hsum word).le) () ()
  refine (Nat.mul_le_mul_right u hr).trans ?_
  rw [Nat.mul_assoc, Nat.add_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hc _)
end Q484.General
