import Q484.Upper.SubboxPhase
import Q484.Upper.PhasePerturbFinal

namespace Q484.TraceNext
open Q484.Upper Q484.Smooth
open Q484.Compression Q484.Corners Matrix
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 7600000

variable {α β K G : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [DecidableEq (α → β)] [Field K]
    [Group G] [Fintype G] [DecidableEq G] {d N J : ℕ} [NeZero N]
    (q : α × β → G → Fin d → ZMod N)

private theorem signedRank (P : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (τ : K →+* ℂ) (ζ : K) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N)) (s : ℤ) (M D : α → Matrix (Fin d) (Fin d) ℂ)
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
    let w := scalarWeights S P (fun (_ : I) a k => ZMod.stdAddChar a ^ s * expWeight k * (s : ℂ)^k)
      (fun f i => (fullJetLift q f i : ZMod N))
    let T := Matrix.blockDiagonal (fun x : Λ × I =>
      globalJetIdeal τ F m L J ((s : ℂ) • E) (ζ ^ s) (fun t => M t.1) q x.1.val x.2)
    let T' := Matrix.blockDiagonal (fun x : Λ × I => retainedMatrix F m L (polyMul
      (phaseCoupling n (w x) (phase S (rowForm E') (fun i => (fullJetLift q x.2 i : ℂ))))))
    C * R = 1 ∧ R * C = 1 ∧ L * (T - C * T' * R).rank ≤
      (Fᶜ).card * (F.card * (m-1)) * Fintype.card (RetainedBox F m L × (Λ × I)) := by
  intro S full F I Λ n C R E E' w T T'
  let r := fun (x : Λ × I) (t : α × β) (j : Fin d) => (fullJetLift q x.2 (t.1,t.2,j) : ℂ)
  have he := globalProper_blocks M D hDM h r n w m L hd
  have eq : (fun x : Λ × I => retainedMatrix F m L (polyMul (phaseCoupling n (w x)
        (phase S (rowForm E) (fun i => (M i.1 *ᵥ r x (i.1,i.2.1)) i.2.2))))) =
      fun x : Λ × I => globalJetIdeal τ F m L J ((s : ℂ) • E) (ζ ^ s) (fun t => M t.1) q x.1.val x.2 := by
    funext x
    have hz (t : α × β) : M t.1 *ᵥ r x t =
        simplexNode (M t.1) (q t (x.2 t).2) (x.2 t).1 := fullJetLift_node q M x.2 t
    have hz' (i : α × (β × Fin d)) : (M i.1 *ᵥ r x (i.1,i.2.1)) i.2.2 =
        simplexNode (M i.1) (q (i.1,i.2.1) (x.2 (i.1,i.2.1)).2) (x.2 (i.1,i.2.1)).1 i.2.2 :=
      congrFun (hz (i.1,i.2.1)) i.2.2
    simp only [hz', w, scalarWeights, fullJetLift_cast, globalJetIdeal, globalResidue, n, S,
      globalSigned_phase τ ζ hζ s]
  dsimp only at he
  rw [eq] at he
  exact he


theorem reindexPhase {k : ℕ} (hq : ∀ r, Function.Bijective (q r)) (e : Fin k ≃ α × β × Fin d)
    (origin delta : ((α × β → JetIndex d J) × (Fin k → Fin N)) → α × β × Fin d → ℤ)
    (hsum : ∀ p j, origin p j + delta p j = boxPosition (jetOrigin N e) p (e.symm j))
    (P : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (s : ℤ) (M D : α → Matrix (Fin d) (Fin d) ℂ)
    (hDM : ∀ t, D t * M t = 1) (h : (α → Fin d) → ℂ) (m L : ℕ)
    {X : Type} [Fintype X] [DecidableEq X] (Z : Matrix X X ℂ)
    (U : Matrix X (RetainedBox (collapsedFull ↥((fullSelectionIndices α (β × Fin d))ᶜ)
        (α → β)) m L × (Subtype P × (α × β → JetIndex d J × G))) ℂ)
    (V : Matrix (RetainedBox (collapsedFull ↥((fullSelectionIndices α (β × Fin d))ᶜ)
        (α → β)) m L × (Subtype P × (α × β → JetIndex d J × G))) X ℂ)
    (hU : U * V = 1) (hV : V * U = 1) (R₀ z tol : ℝ) (htol : 0 ≤ tol)
    (hP : ((N:ℝ)*J)^Fintype.card α ≤ (2:ℝ)^(R₀^z))
    (r₁ : ℕ) (hL : 0 < L) (hJ : 0 < J) (hr : 2 ≤ r₁)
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
      globalJetIdeal (RingHom.id ℂ) F m L J ((s : ℂ) • E) (ZMod.stdAddChar (1 : ZMod N) ^ s) (fun t => M t.1) q x.1.val x.2)
    let W := α × β → JetIndex d J
    let B := Fin k → Fin N
    let f := (Equiv.refl (RetainedBox F m L)).prodCongr
      ((Equiv.refl Λ).prodCongr (jetBoxEquiv q hq e J))
    let left := (U * C).submatrix id f
    let right := (R * V).submatrix f id
    let r := fun (p : W × B) j => (origin p j : ZMod N)
    let ρ := fun (p : W × B) j => (origin p j : ℂ)
    let δ := fun p j => (delta p j : ZMod N)
    let Δ := fun p j => (delta p j : ℂ)
    let χ := fun (_ : W × B) (x : ZMod N) (j : ℕ) =>
      ZMod.stdAddChar x ^ s * expWeight j * (s : ℂ)^j
    let T' := Matrix.blockDiagonal (fun x : Λ × W × B => retainedMatrix F m L (polyMul
      (phaseCoupling n (scalarWeights S P χ (r + δ) x) (phase S (rowForm E') ((ρ + Δ) x.2)))))
    r₁^18 * ((Fᶜ).card * (F.card * m)) ≤ L →
    4 * r₁^3 * (Z - U * T * V).rank ≤ Fintype.card X →
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧
    (∀ i (p : ↥S), ‖∏ j ∈ p.val, (ρ + Δ) i j‖ ≤ B₀) ∧
    (∃ L₀ E₀ : Matrix X X ℂ, Z - left * T' * right = L₀ + E₀ ∧
      2 * r₁^3 * L₀.rank ≤ Fintype.card X ∧ ∀ i j, ‖E₀ i j‖ ≤ tol) ∧
    B₀ ≤ (2:ℝ)^(R₀^z) := by
  intro S full F I Λ n C R E E' T W B f left right r ρ δ Δ χ T' hb hZ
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
      exact ht.trans (hsum p j).symm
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
  obtain ⟨hC,hR,hT⟩ := signedRank (J := J) q P (RingHom.id ℂ)
    (ZMod.stdAddChar (1 : ZMod N)) rfl s M D hDM h m L hd
  let a := J * (Z - U * T * V).rank
  have ha₀ : 4 * r₁^3 * a ≤ J * Fintype.card X := by
    unfold a
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ hZ
  obtain ⟨hc,hr',ht⟩ := globalCompose U V C R hU hV hC hR Z T A
    (show J * (Z - U * T * V).rank ≤ a from le_rfl) hT
  obtain ⟨_,_,he⟩ := globalReorder f (U * C) (R * V) hc hr' A T' ha
  refine ⟨((N:ℝ)*J)^Fintype.card α, by positivity, ?_, ⟨Z - left * T' * right, 0, (add_zero _).symm, ?_, fun i j => ?_⟩, hP⟩
  · intro i p
    have eq (j : α × β × Fin d) : (ρ + Δ) i j =
        (subboxOrigin e 1 i j : ℂ) + (subboxOffset e 1 i j : ℂ) := by
      simp only [Pi.add_apply, ρ, Δ, ← Int.cast_add, hsum, subboxOrigin, subboxOffset,
        sub_add_cancel, boxPosition]
    simp_rw [eq]
    exact subboxProduct e 1 (NeZero.pos N) hJ i p
  · unfold left right
    rw [he]
    exact subboxRankNat hL hJ hr ht (phaseCardEq hV hU) ha₀ hb
  · simpa using htol

end
end Q484.TraceNext
