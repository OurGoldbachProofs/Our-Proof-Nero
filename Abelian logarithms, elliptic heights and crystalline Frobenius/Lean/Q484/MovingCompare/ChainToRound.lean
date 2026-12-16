import Q484.MovingCompare.RoundRealized
import Q484.MovingCompare.ChainLocal

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral

variable {X Y S : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

private theorem reverseGauge (e : X ≃ Y) (B : S → Matrix X X ℂ)
    (M : S → Matrix Y Y ℂ) (h : ∀ z, (B z).submatrix e.symm e.symm = M z)
    (label : ℕ → S) (n : ℕ) :
    (((List.range n).reverse.map label).map B).prod.submatrix e.symm e.symm =
      gaugeProduct (fun j => M (label j)) n := by
  induction n with
  | zero =>
    ext i j : 1
    simp [gaugeProduct, Matrix.one_apply]
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, List.map_cons, List.prod_cons, gaugeProduct,
      ← ih, ← h]
    ext i j : 1
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    exact (e.symm.sum_comp (fun t => B (label n) (e.symm i) t *
      (((List.range n).reverse.map label).map B).prod t (e.symm j))).symm

variable {s d A ρ : ℕ} {I H : Type} [Fintype I] [Fintype H]
  [DecidableEq I] [DecidableEq H]

set_option maxHeartbeats 2500000 in
theorem chainToRound (e : X ≃ RoundState A I H)
    (main correction : S → Matrix X X ℂ)
    (word : (Fin s → Fin 2) → List S)
    (left : Matrix (ChainEnd s d) X ℂ) (right : Matrix X (ChainEnd s d) ℂ)
    (label : (Fin s → Fin 2) → ℕ → S)
    (hw : ∀ w, word w = (List.range s).reverse.map (label w))
    (c : S → Fin A → Matrix H H ℂ)
    (P : S → Matrix (RoundState A I H) (Fin ρ) ℂ)
    (Q : S → Matrix (Fin ρ) (RoundState A I H) ℂ)
    (hm : ∀ a, (main a).submatrix e.symm e.symm = assignedBlocks (repeatedInput I (c a)))
    (hc : ∀ a, (correction a).submatrix e.symm e.symm = P a * Q a)
    {B D : ℝ} (hl : ∀ i j, ‖left i j‖ ≤ B) (hr : ∀ i j, ‖right i j‖ ≤ D) :
    let L := left.submatrix id e.symm
    let R := right.submatrix e.symm id
    (∀ i j, ‖L i j‖ ≤ B) ∧ (∀ i j, ‖R i j‖ ≤ D) ∧
    orbitSlice (fun a => main a + correction a) word left right =
      roundChain (fun w j => assignedBlocks (repeatedInput I (c (label w j))) +
        P (label w j) * Q (label w j)) L R := by
  intro L R
  refine ⟨fun i j => hl i (e.symm j),fun i j => hr (e.symm i) j,?_⟩
  let F := fun a => main a + correction a
  let M := fun a => assignedBlocks (repeatedInput I (c a)) + P a * Q a
  have eq (a) : (F a).submatrix e.symm e.symm = M a := by
    unfold M
    rw [← hm, ← hc]
    rfl
  funext k
  let w := k.1 0
  let i := (k.1 2, k.2 1)
  let j := (k.1 1, k.2 0)
  change (left * ((word w).map F).prod * right) i j =
    (L * gaugeProduct (fun t => M (label w t)) s * R) i j
  rw [hw, ← reverseGauge e F M eq (label w) s]
  let N := (((List.range s).reverse.map (label w)).map F).prod
  have hmul (t) : (left * N) i (e.symm t) =
      (L * N.submatrix e.symm e.symm) i t :=
    (e.symm.sum_comp (fun r => left i r * N r (e.symm t))).symm
  exact ((e.symm.sum_comp (fun r => (left * N) i r * right r j)).symm.trans
    (Finset.sum_congr rfl fun t _ => congrArg (fun z => z * right (e.symm t) j) (hmul t)))

end Q484.MovingCompare
