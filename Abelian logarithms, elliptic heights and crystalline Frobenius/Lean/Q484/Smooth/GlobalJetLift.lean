import Q484.Smooth.GlobalPhysical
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

def fullJetLift (f : α × β → JetIndex d J × G) (i : α × (β × Fin d)) : ℤ :=
  let r := (i.1,i.2.1)
  ((q r (f r).2 i.2.2).val : ℤ) + (N : ℤ) * ((f r).1.val i.2.2 : ℤ)

theorem fullJetLift_cast (f : α × β → JetIndex d J × G) (i : α × (β × Fin d)) :
    (fullJetLift q f i : ZMod N) = q (i.1,i.2.1) (f (i.1,i.2.1)).2 i.2.2 := by
  simp [fullJetLift]

theorem fullJetLift_node (M : α → Matrix (Fin d) (Fin d) ℂ)
    (f : α × β → JetIndex d J × G) (r : α × β) :
    M r.1 *ᵥ (fun j => (fullJetLift q f (r.1,r.2,j) : ℂ)) =
      simplexNode (M r.1) (q r (f r).2) (f r).1 := by
  simp [simplexNode, fullJetLift, Pi.smul_def, Pi.add_def, smul_eq_mul]

theorem fullJetLift_rank (P : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (τ : K →+* ℂ) (ζ : K) (M D : α → Matrix (Fin d) (Fin d) ℂ)
    (hDM : ∀ t, D t * M t = 1) (h : (α → Fin d) → ℂ) (m L : ℕ)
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
    let w := scalarWeights S P (fun (_ : I) a k => τ (ζ ^ a.val) * expWeight k)
      (fun f i => (fullJetLift q f i : ZMod N))
    let T := Matrix.blockDiagonal (fun x : Λ × I =>
      globalJetIdeal τ F m L J E ζ (fun t => M t.1) q x.1.val x.2)
    let T' := Matrix.blockDiagonal (fun x : Λ × I => retainedMatrix F m L (polyMul
      (phaseCoupling n (w x) (phase S (rowForm E') (fun i => (fullJetLift q x.2 i : ℂ))))))
    C * R = 1 ∧ R * C = 1 ∧ L * (T - C * T' * R).rank ≤
      (Fᶜ).card * (F.card * (m-1)) * Fintype.card (RetainedBox F m L × (Λ × I)) := by
  intro S full F I Λ n C R E E' w T T'
  let r := fun (x : Λ × I) (t : α × β) (j : Fin d) => (fullJetLift q x.2 (t.1,t.2,j) : ℂ)
  have he := globalProper_blocks M D hDM h r n w m L hd
  have eq : (fun x : Λ × I => retainedMatrix F m L (polyMul (phaseCoupling n (w x)
        (phase S (rowForm E) (fun i => (M i.1 *ᵥ r x (i.1,i.2.1)) i.2.2))))) =
      fun x : Λ × I => globalJetIdeal τ F m L J E ζ (fun t => M t.1) q x.1.val x.2 := by
    funext x
    have hz (t : α × β) : M t.1 *ᵥ r x t =
        simplexNode (M t.1) (q t (x.2 t).2) (x.2 t).1 := fullJetLift_node q M x.2 t
    have hz' (i : α × (β × Fin d)) : (M i.1 *ᵥ r x (i.1,i.2.1)) i.2.2 =
        simplexNode (M i.1) (q (i.1,i.2.1) (x.2 (i.1,i.2.1)).2) (x.2 (i.1,i.2.1)).1 i.2.2 :=
      congrFun (hz (i.1,i.2.1)) i.2.2
    simp only [hz', w, scalarWeights, fullJetLift_cast, globalJetIdeal, globalResidue, n, S]
  dsimp only at he
  rw [eq] at he
  exact he

end
end Q484.Smooth
