import Q484.General.FieldLetterDifference
namespace Q484.General
open Q484.Upper Q484.Smooth Q484.Compression Q484.Corners Q484.Local
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

theorem physical_word_replacement {α β σ K G Ξ F : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] 
    [Fintype σ] [DecidableEq σ] [Field K] [NumberField K] [Field F]
    [Group G] [Fintype G] [DecidableEq G] {d N k : ℕ} [NeZero N]
    (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (full : Finset σ) (m J J₀ : ℕ) (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (s : Ξ → ℤ)
    (Z₀ : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (w : ↥(allSelections α (β × Fin d)) → σ → K)
    (χ : α × β → G → G →* Kˣ) (ζ : K) (Q : α × β → G → Fin d → ZMod N)
    (ρ : K →+* F) (V : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) F)
    {r : ℕ} (hV : ∀ i, ((Z₀ i).map ρ - V i).rank ≤ r) :
    let A := letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q
    let B := localPhysicalLetter P₀ full m J J₀ letter s Z₀ w χ ζ Q ρ V
    let X := Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))
    ∀ (corr : Matrix X X K) (word : List Ξ),
      (((word.map (fun i => A i * corr)).prod).map ρ -
        (word.map (fun i => B i)).prod).rank ≤
      word.length * (Fintype.card (Subtype P₀) * (Fintype.card (RetainedBox full m J) *
        (Fintype.card (α × β) * r * Fintype.card (JetIndex d J₀ × G) ^ (Fintype.card (α × β) - 1))) +
        (1 - corr).rank) := by
  intro A B X corr word
  let cost := Fintype.card (Subtype P₀) * (Fintype.card (RetainedBox full m J) *
    (Fintype.card (α × β) * r * Fintype.card (JetIndex d J₀ × G) ^ (Fintype.card (α × β) - 1)))
  have h (l : Ξ) : ((A l * corr).map ρ - B l).rank ≤ cost + (1 - corr).rank := by
    refine (field_letter_difference P₀ full m J J₀ letter s Z₀ w χ ζ Q ρ V hV l corr).trans ?_
    apply Nat.add_le_add_right
    cases letter l
    · exact le_rfl
    · exact Nat.zero_le _
  have hsum (l : List Ξ) : (l.map fun _ => cost + (1 - corr).rank).sum =
      l.length * (cost + (1 - corr).rank) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul, add_comm]
  have hr := wordUnused (K := fun _ : Unit => F) (fun _ : Unit => ρ)
    (fun _ : Unit => (word.map (fun i => A i * corr)).prod)
    (fun _ _ => (word.map (fun i => B i)).prod)
    (fun _ => word) (fun i => A i * corr) (fun _ i => B i)
    (fun _ => cost + (1 - corr).rank) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => h) (unused := word.length * (cost + (1 - corr).rank))
    (fun _ => (hsum word).le) () ()
  exact hr
end Q484.General

