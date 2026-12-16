import Q484.Smooth.GlobalSignedLift
import Q484.Smooth.GlobalCompose
import Q484.Smooth.GlobalJetLift
import Q484.Smooth.GlobalProperBlocks
import Q484.Corners.Physical

namespace Q484.Smooth
open Q484.Compression Q484.Corners Matrix
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 7600000

variable {α β K G : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [DecidableEq (α → β)] [Field K] [NumberField K]
    [Group G] [Fintype G] [DecidableEq G] {d N J : ℕ} [NeZero N]
    (q : α × β → G → Fin d → ZMod N)

theorem fullJetLift_composite (P : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (τ : K →+* ℂ) (ζ : K) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N)) (s : ℤ) (M D : α → Matrix (Fin d) (Fin d) ℂ)
    (hDM : ∀ t, D t * M t = 1) (h : (α → Fin d) → ℂ) (m L : ℕ)
    {X : Type} [Fintype X] [DecidableEq X] (Z : Matrix X X K)
    (U : Matrix X (RetainedBox (collapsedFull ↥((fullSelectionIndices α (β × Fin d))ᶜ)
        (α → β)) m L × (Subtype P × (α × β → JetIndex d J × G))) ℂ)
    (V : Matrix (RetainedBox (collapsedFull ↥((fullSelectionIndices α (β × Fin d))ᶜ)
        (α → β)) m L × (Subtype P × (α × β → JetIndex d J × G))) X ℂ)
    (hU : U * V = 1) (hV : V * U = 1) (a : ℕ)
    (hd : 0 < ((collapsedFull ↥((fullSelectionIndices α (β × Fin d))ᶜ) (α → β))ᶜ).card) :
    let S := allSelections α (β × Fin d)
    let full := fullSelectionIndices α (β × Fin d)
    let F := collapsedFull ↥(fullᶜ) (α → β)
    let I := α × β → JetIndex d J × G
    let Λ := Subtype P
    let n := L + F.card * (m-1)
    let C := Matrix.blockDiagonal (fun _ : Λ × I =>
      retainedMatrix F m L (subEnd (globalProper (α → β) (fun t : α × β => M t.1))))
    let R := Matrix.blockDiagonal (fun _ : Λ × I =>
      retainedMatrix F m L (subEnd (globalProper (α → β) (fun t : α × β => D t.1))))
    let E := expandMatrix full (fullDirectionMatrix β h)
    let E' := expandMatrix full (fullDirectionMatrix β (globalFullTransform M h))
    let w := scalarWeights S P (fun (_ : I) a k => ZMod.stdAddChar a ^ s * expWeight k * (s : ℂ)^k)
      (fun f i => (fullJetLift q f i : ZMod N))
    let T := Matrix.blockDiagonal (fun x : Λ × I =>
      globalJetIdeal τ F m L J ((s : ℂ) • E) (ζ ^ s) (fun t => M t.1) q x.1.val x.2)
    let T' := Matrix.blockDiagonal (fun x : Λ × I => retainedMatrix F m L (polyMul
      (phaseCoupling n (w x) (phase S (rowForm E') (fun i => (fullJetLift q x.2 i : ℂ))))))
    J * (Z.map τ - U * T * V).rank ≤ a →
    (U * C) * (R * V) = 1 ∧ (R * V) * (U * C) = 1 ∧
    L * J * (Z.map τ - (U * C) * T' * (R * V)).rank ≤ L * a +
      J * ((Fᶜ).card * (F.card * (m-1)) * Fintype.card (RetainedBox F m L × (Λ × I))) := by
  intro S full F I Λ n C R E E' w T T' hZ
  obtain ⟨hc,hr,ht⟩ := fullJetLift_signed_rank (J := J) q P τ ζ hζ s M D hDM h m L hd
  exact globalCompose U V C R hU hV hc hr (Z.map τ) T T' hZ ht

end
end Q484.Smooth
