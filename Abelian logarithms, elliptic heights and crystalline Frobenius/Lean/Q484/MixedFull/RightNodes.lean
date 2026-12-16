import Q484.MixedFull.RightGrid
import Q484.General.JointBlockDifference

namespace Q484.Mixed
open Q484.Local MvPolynomial
open scoped Classical
set_option maxHeartbeats 1600000

theorem rightGrid_family {F I V Ω P : Type} [Field F] [Fintype I] [DecidableEq I]
    (places : Finset P) (K : ↥places → Type) [∀ v, NormedField (K v)]
    [∀ v, IsUltrametricDist (K v)] (embed : ∀ v, F →+* K v) (point : ∀ v, V → K v)
    (π : P → Equiv.Perm I) (raw : Ω → Matrix I I (MvPolynomial V F))
    (A : Ω → Matrix I I F) (R U : Matrix I I F) (lift : P → Ω → Matrix I I F)
    (original : ∀ v, Ω → Matrix I I (K v)) (deleted degree : ℕ) (ε : ℝ)
    (hd : ∀ u i j, (raw u i j).totalDegree ≤ degree)
    (hu : ∀ v u, ((A u).map (embed v) - original v u).rank ≤ deleted) :
    let sample := fun (v : ↥places) u => ((waveShear (π v.val) (raw u)).map
      (MvPolynomial.map (embed v))).map (eval (point v))
    let residual := fun v u => (A u * R).map (embed v) - original v u +
      sample v u * (1 - (waveShear (π v.val) U).map (embed v))
    let replacement := fun v u => rightGrid (π v) (raw u) U (lift v u)
    (∀ (v : ↥places) u, ((lift v.val u).map (embed v)).rank ≤ (residual v u).rank) →
    (∀ v u i j, ‖(original v u - sample v u) i j‖ ≤ ε) →
    (∀ v u i j, ‖(residual v u - (lift v.val u).map (embed v)) i j‖ ≤ ε) →
    (∀ v ∈ places, ∀ u i j, (replacement v u i j).totalDegree ≤ degree) ∧
    (∀ v u i j, ‖embed v ((A u * R) i j) -
      eval (point v) (MvPolynomial.map (embed v) (replacement v.val u i j))‖ ≤ ε) ∧
    ∀ v ∈ places, ∀ u (x : V → F) (σ : F →+* ℂ),
      (((replacement v u).map (eval x)).map σ -
        ((waveShear (π v) (raw u)).map (eval x)).map σ).rank ≤
        deleted + (1 - R).rank + 2 * (1 - U).rank := by
  intro sample residual replacement hr ht hl
  have pair (v : ↥places) (u : Ω) := rightGrid_pair (embed v) (point v) (π v.val)
    (raw u) (A u) R U (lift v.val u) (original v u) deleted degree ε (hd u)
    (hu v u) (hr v u) (ht v u) (hl v u)
  refine ⟨fun v hv u => (pair ⟨v,hv⟩ u).2.1, fun v u => (pair v u).2.2, ?_⟩
  intro v hv u x σ
  have bound := (Q484.General.rank_map_lower (embed ⟨v,hv⟩) (lift v u)).trans
    (pair ⟨v,hv⟩ u).1
  have node := rightGrid_node (RingHom.id F) x (π v) (raw u) U (lift v u)
  have eq (M : Matrix I I (MvPolynomial V F)) :
      M.map (MvPolynomial.map (RingHom.id F)) = M := by
    ext i j m
    simp only [Matrix.map_apply, MvPolynomial.coeff_map, RingHom.id_apply]
  rw [eq, eq] at node
  have trans (B D : Matrix I I F) : (B.map σ - D.map σ).rank ≤ (B - D).rank := by
    have he : B.map σ - D.map σ = (B - D).map σ := by ext i j; simp
    rw [he]
    exact wave_rank_scalar σ _
  exact (trans _ _).trans (node.trans (by omega))

end Q484.Mixed
