import Q484.Smooth.GlobalComposite
import Q484.Smooth.GlobalReorder
import Q484.Corners.JetPhase
import Q484.Smooth.GlobalCompose
import Q484.Smooth.GlobalJetLift
import Q484.Smooth.GlobalProperBlocks
import Q484.Corners.Physical

namespace Q484.Smooth
open Q484.Compression Q484.Corners Matrix
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 12500000

variable {α β K G : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [DecidableEq (α → β)] [Field K] [NumberField K]
    [Group G] [Fintype G] [DecidableEq G] {d N J : ℕ} [NeZero N]
    (q : α × β → G → Fin d → ZMod N)

theorem fullJetLift_subboxes (side : ℕ) {k : ℕ} (hq : ∀ r, Function.Bijective (q r)) (e : Fin k ≃ α × β × Fin d) (P : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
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
    let r := fun (p : W × B) j => (origin p j : ZMod N)
    let ρ := fun (p : W × B) j => (origin p j : ℂ)
    let δ := fun p j => (delta p j : ZMod N)
    let Δ := fun p j => (delta p j : ℂ)
    let χ := fun (_ : W × B) (x : ZMod N) (j : ℕ) =>
      ZMod.stdAddChar x ^ s * expWeight j * (s : ℂ)^j
    let T' := Matrix.blockDiagonal (fun x : Λ × W × B => retainedMatrix F m L (polyMul
      (phaseCoupling n (scalarWeights S P χ (r + δ) x) (phase S (rowForm E') ((ρ + Δ) x.2)))))
    J * (Z.map τ - U * T * V).rank ≤ a →
    left * right = 1 ∧ right * left = 1 ∧
    L * J * (Z.map τ - left * T' * right).rank ≤ L * a +
      J * ((Fᶜ).card * (F.card * (m-1)) * Fintype.card (RetainedBox F m L × (Λ × I))) := by
  intro S full F I Λ n C R E E' T W B f left right origin delta r ρ δ Δ χ T' hZ
  let H := fun (l : Λ) (y : α × β × Fin d → ZMod N) (z : α × β × Fin d → ℂ) =>
    retainedMatrix F m L (polyMul (phaseCoupling n
      (fun j => ZMod.stdAddChar (∑ c : ↥S, (∏ i ∈ c.val, y i) * l.val c) ^ s *
        expWeight j * (s : ℂ)^j) (phase S (rowForm E') z)))
  let A := Matrix.blockDiagonal (fun x : Λ × I =>
    H x.1 (fun i => (fullJetLift q x.2 i : ZMod N)) (fun i => (fullJetLift q x.2 i : ℂ)))
  have ha : A.submatrix f f = T' := by
    let u := (Equiv.refl Λ).prodCongr (jetBoxEquiv q hq e J)
    have hp (p : W × B) (j : α × β × Fin d) :
        fullJetLift q (jetBoxEquiv q hq e J p) j = origin p j + delta p j := by
      have ht := jetBox_lift q hq e p (e.symm j)
      rw [e.apply_symm_apply] at ht
      simpa only [origin,delta,sub_add_cancel,boxPosition] using ht
    have hz (p : W × B) :
        (fun j => (fullJetLift q (jetBoxEquiv q hq e J p) j : ZMod N)) = (r + δ) p := by
      funext j
      simp only [hp, Int.cast_add, Pi.add_apply, r, δ]
    have hc (p : W × B) :
        (fun j => (fullJetLift q (jetBoxEquiv q hq e J p) j : ℂ)) = (ρ + Δ) p := by
      funext j
      simp only [hp, Int.cast_add, Pi.add_apply, ρ, Δ]
    change A.submatrix (Prod.map id u) (Prod.map id u) =
      Matrix.blockDiagonal (fun p : Λ × W × B => H p.1 ((r + δ) p.2) ((ρ + Δ) p.2))
    ext ⟨i,p⟩ ⟨j,t⟩ : 1
    by_cases ht : p = t
    · subst t
      simp only [A, Matrix.submatrix_apply, Prod.map_apply, Matrix.blockDiagonal_apply,
        if_true, id_eq]
      change H p.1 (fun z => (fullJetLift q (jetBoxEquiv q hq e J p.2) z : ZMod N))
        (fun z => (fullJetLift q (jetBoxEquiv q hq e J p.2) z : ℂ)) i j = _
      rw [hz, hc]
    · simp [A, Matrix.blockDiagonal_apply, ht]
  obtain ⟨hc,hr,ht⟩ := fullJetLift_composite q P τ ζ hζ s M D hDM h m L Z U V hU hV a hd hZ
  obtain ⟨hl,hr',he⟩ := globalReorder f (U * C) (R * V) hc hr A T' ha
  refine ⟨hl,hr',?_⟩
  unfold left right
  rw [he]
  exact ht

end
end Q484.Smooth



