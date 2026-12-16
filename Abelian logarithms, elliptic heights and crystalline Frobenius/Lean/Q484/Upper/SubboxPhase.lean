import Q484.Smooth.GlobalSubboxes
import Q484.Upper.SubboxRank
import Q484.Upper.SubboxProduct
import Q484.Smooth.GlobalComposite
import Q484.Smooth.GlobalReorder
import Q484.Corners.JetPhase
import Q484.Smooth.GlobalCompose
import Q484.Smooth.GlobalJetLift
import Q484.Smooth.GlobalProperBlocks
import Q484.Corners.Physical

namespace Q484.Upper
open Q484.Smooth
open Q484.Compression Q484.Corners Matrix
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 12500000

variable {α β K G : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [DecidableEq (α → β)] [Field K] [NumberField K]
    [Group G] [Fintype G] [DecidableEq G] {d N J : ℕ} [NeZero N]
    (q : α × β → G → Fin d → ZMod N)

theorem subboxPhase (side : ℕ) {k : ℕ} (hq : ∀ r, Function.Bijective (q r)) (e : Fin k ≃ α × β × Fin d) (P : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (τ : K →+* ℂ) (ζ : K) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N)) (s : ℤ) (M D : α → Matrix (Fin d) (Fin d) ℂ)
    (hDM : ∀ t, D t * M t = 1) (h : (α → Fin d) → ℂ) (m L : ℕ)
    {X : Type} [Fintype X] [DecidableEq X] (Z : Matrix X X K)
    (U : Matrix X (RetainedBox (collapsedFull ↥((fullSelectionIndices α (β × Fin d))ᶜ)
        (α → β)) m L × (Subtype P × (α × β → JetIndex d J × G))) ℂ)
    (V : Matrix (RetainedBox (collapsedFull ↥((fullSelectionIndices α (β × Fin d))ᶜ)
        (α → β)) m L × (Subtype P × (α × β → JetIndex d J × G))) X ℂ)
    (hU : U * V = 1) (hV : V * U = 1) (a r : ℕ)
    (hL : 0 < L) (hJ : 0 < J) (hr : 2 ≤ r)
    (ha : 4*r^3*a ≤ J*Fintype.card X)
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
    let T := Matrix.blockDiagonal (fun x : Λ × I =>
      globalJetIdeal τ F m L J ((s : ℂ) • E) (ζ ^ s) (fun t => M t.1) q x.1.val x.2)
    let W := α × β → JetIndex d J
    let B := Fin k → Fin N
    let f := (Equiv.refl (RetainedBox F m L)).prodCongr
      ((Equiv.refl Λ).prodCongr (jetBoxEquiv q hq e J))
    let left := (U * C).submatrix id f
    let right := (R * V).submatrix f id
    let origin := fun (p : W × B) j => jetOrigin N e p.1 (e.symm j) +
      ((p.2 (e.symm j)).val : ℤ) - (((p.2 (e.symm j)).val % side : ℕ) : ℤ)
    let delta := fun (p : W × B) j => (((p.2 (e.symm j)).val % side : ℕ) : ℤ)
    let r₀ := fun (p : W × B) j => (origin p j : ZMod N)
    let ρ := fun (p : W × B) j => (origin p j : ℂ)
    let δ := fun p j => (delta p j : ZMod N)
    let Δ := fun p j => (delta p j : ℂ)
    let χ := fun (_ : W × B) (x : ZMod N) (j : ℕ) =>
      ZMod.stdAddChar x ^ s * expWeight j * (s : ℂ)^j
    let T' := Matrix.blockDiagonal (fun x : Λ × W × B => retainedMatrix F m L (polyMul
      (phaseCoupling n (scalarWeights S P χ (r₀ + δ) x) (phase S (rowForm E') ((ρ + Δ) x.2)))))
    Fintype.card (RetainedBox F m L × (Λ × I)) = Fintype.card X →
    r^18 * ((Fᶜ).card * (F.card * m)) ≤ L →
    J * (Z.map τ - U * T * V).rank ≤ a →
    left * right = 1 ∧ right * left = 1 ∧
    (∀ i (p : ↥S), ‖∏ j ∈ p.val, (ρ + Δ) i j‖ ≤ ((N:ℝ)*J)^Fintype.card α) ∧
    2 * r^3 * (Z.map τ - left * T' * right).rank ≤ Fintype.card X := by
  intro S full F I Λ n C R E E' T W B f left right origin delta r' ρ δ Δ χ T' he hb hZ
  obtain ⟨h₁,h₂,hrank⟩ :=
    fullJetLift_subboxes q side hq e P τ ζ hζ s M D hDM h m L Z U V hU hV a hd hZ
  refine ⟨h₁,h₂,fun i p => subboxProduct e side (NeZero.pos N) hJ i p,?_⟩
  exact subboxRankNat hL hJ hr hrank he ha hb

end

end Q484.Upper

