import Q484.Upper.PolyRegister
import Q484.Upper.LetterBlocks

namespace Q484.General
open Q484.Upper
open Q484.Smooth Q484.Local Q484.Compression Q484.Corners
open scoped Classical Kronecker
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

private theorem seriesTranslation {I K : Type} [Fintype I] [DecidableEq I] [Field K]
    (e : Equiv.Perm I) (M : Matrix I I K) (n : ℕ) (h : waveShear e M = M) :
    waveShear e (jetSeriesK n M) = jetSeriesK n M := by
  have hp (k : ℕ) : waveShear e (M ^ k) = M ^ k := by
    induction k with
    | zero =>
      rw [pow_zero]
      ext i j
      simp [waveShear, Matrix.one_apply]
    | succ k ih => rw [pow_succ, ← waveShear_mul, ih, h]
  ext i j
  simp only [waveShear, Matrix.submatrix_apply, jetSeriesK, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.smul_apply]
  exact congrArg (fun x : K => (k.factorial : K)⁻¹ • x) (congrFun (congrFun (hp k) i) j)

private theorem jetDualMask {σ G C R α K : Type} [Field K] [Group G] [Fintype G]
    [DecidableEq G] [Fintype C] [Fintype σ] [DecidableEq σ]
    [Fintype R] [DecidableEq R] [Fintype α] {d : ℕ}
    (full : Finset σ) (m L J : ℕ) (v : α → σ → K) (w : α → R → List (Fin d))
    (χ χ' : C → G →* Kˣ) (μ : RetainedBox full m L → C → K) (p : Equiv.Perm G)
    (hp : ∀ c g, χ c (p g) = χ' c g) :
    let e := Equiv.prodCongr (Equiv.prodCongr (Equiv.refl (RetainedBox full m L))
      p) (Equiv.refl (R → JetIndex d J))
    waveShear e (jetLetter full m L J v w χ μ) = jetLetter full m L J v w χ' μ := by
  intro e
  have he (x : (RetainedBox full m L × G) × (R → JetIndex d J)) :
      e x = ((x.1.1, p x.1.2), x.2) := rfl
  unfold jetLetter
  rw [← waveShear_mul]
  congr 1
  · ext i j
    simp only [waveShear, Matrix.submatrix_apply, finiteJetK, Matrix.of_apply,
      he, jetFourierPhase, hp]
  · apply seriesTranslation
    ext i j
    simp only [waveShear, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, he,
      Equiv.apply_eq_iff_eq]

theorem polyRegister_dualMask {α β σ K G Λ : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Fintype σ] [DecidableEq σ] [Field K] [NumberField K]
    [Group G] [Fintype G] [DecidableEq G] [DecidableEq Λ] {d N : ℕ} [NeZero N]
    (full : Finset σ) (m L J : ℕ)
    (v : ↥(allSelections α (β × Fin d)) → σ → K)
    (χ : α × β → G → G →* Kˣ) (ζ : K)
    (q : α × β → G → Fin d → ZMod N)
    (l : Λ → ↥(allSelections α (β × Fin d)) → ZMod N)
    (π : Equiv.Perm (JetIndex d J × G)) (e : G ≃* G)
    (hπ : ∀ j g, π (j,g) = (j,e g)) :
    waveShear (polyRegister Λ (RetainedBox full m L) (α × β) π)
      (globalBlocks (fun x => globalJet full m L J v χ ζ q (l x))) =
      globalBlocks (fun x => globalJet full m L J v
        (fun a i => (χ a i).comp e.toMonoidHom) ζ q (l x)) := by
  ext i j
  let p : Equiv.Perm (α × β → G) :=
    { toFun := fun g a => e (g a)
      invFun := fun g a => e.symm (g a)
      left_inv := by intro g; funext a; exact e.symm_apply_apply _
      right_inv := by intro g; funext a; exact e.apply_symm_apply _ }
  have hh (x : Λ) := jetDualMask full m L J v (multiJetWord pattern) (multiCharacter χ)
    (multiCharacter (fun a i => (χ a i).comp e.toMonoidHom))
    (fun _ g => ζ ^ (globalResidue (l x) (fun r => q r (g r))).val) p (by intro c g; rfl)
  simp only [waveShear, Matrix.submatrix_apply, globalBlocks, Matrix.blockDiagonal_apply,
    Prod.fst_swap, Prod.snd_swap, polyRegister, Equiv.coe_fn_mk, hπ]
  split
  · exact congrFun (congrFun (hh _) i.2) j.2
  · rfl

end Q484.General


