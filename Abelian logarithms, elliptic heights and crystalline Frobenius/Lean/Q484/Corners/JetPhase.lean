import Q484.Corners.JetBoxes

namespace Q484.Corners
open Q484.Smooth
open scoped Classical
set_option maxHeartbeats 2000000

variable {α β G Y T : Type} [DecidableEq α] [DecidableEq β] [DecidableEq G]
    [DecidableEq Y] {d N k J : ℕ} [NeZero N]
    (q : α × β → G → Fin d → ZMod N)
    (hq : ∀ r, Function.Bijective (q r))
    (e : Fin k ≃ α × β × Fin d)

theorem jetBox_phase
    (H : Y → (α × β × Fin d → ZMod N) → (α × β × Fin d → ℂ) → Matrix T T ℂ) :
    let W := α × β → JetIndex d J
    let I := Fin k → Fin N
    let U := α × β → JetIndex d J × G
    let E := Equiv.prodCongr (Equiv.refl Y) (jetBoxEquiv q hq e J)
    let origin := fun (w : W) j => jetOrigin N e w (e.symm j)
    let delta := fun (p : W × I) j => ((p.2 (e.symm j)).val : ℤ)
    let r := fun (p : W × I) j => (origin p.1 j : ZMod N)
    let ρ := fun (p : W × I) j => (origin p.1 j : ℂ)
    let δ := fun p j => (delta p j : ZMod N)
    let Δ := fun p j => (delta p j : ℂ)
    let B := Matrix.blockDiagonal (fun p : Y × U =>
      H p.1 (fun j => (fullJetLift q p.2 j : ZMod N)) (fun j => (fullJetLift q p.2 j : ℂ)))
    B.submatrix (Prod.map id E) (Prod.map id E) =
      Matrix.blockDiagonal (fun p : Y × W × I => H p.1 ((r + δ) p.2) ((ρ + Δ) p.2)) := by
  intro W I U E origin delta r ρ δ Δ B
  have hp (p : W × I) (j : α × β × Fin d) :
      fullJetLift q (jetBoxEquiv q hq e J p) j = origin p.1 j + delta p j := by
    have ht := jetBox_lift q hq e p (e.symm j)
    rw [e.apply_symm_apply] at ht
    exact ht
  have hz (p : W × I) :
      (fun j => (fullJetLift q (jetBoxEquiv q hq e J p) j : ZMod N)) = (r + δ) p := by
    funext j
    simp only [hp, Int.cast_add, Pi.add_apply, r, δ]
  have hc (p : W × I) :
      (fun j => (fullJetLift q (jetBoxEquiv q hq e J p) j : ℂ)) = (ρ + Δ) p := by
    funext j
    simp only [hp, Int.cast_add, Pi.add_apply, ρ, Δ]
  have pull {A B' : Type} [DecidableEq A] [DecidableEq B']
      (f : A ≃ B') (M : B' → Matrix T T ℂ) :
      (Matrix.blockDiagonal M).submatrix (Prod.map id f) (Prod.map id f) =
        Matrix.blockDiagonal (fun i => M (f i)) := by
    ext ⟨x,i⟩ ⟨y,j⟩
    simp [Matrix.blockDiagonal, Matrix.submatrix]
  unfold B
  rw [pull]
  apply congrArg Matrix.blockDiagonal
  funext p
  change H p.1 (fun j => (fullJetLift q (jetBoxEquiv q hq e J p.2) j : ZMod N))
    (fun j => (fullJetLift q (jetBoxEquiv q hq e J p.2) j : ℂ)) = _
  rw [hz, hc]

end Q484.Corners
