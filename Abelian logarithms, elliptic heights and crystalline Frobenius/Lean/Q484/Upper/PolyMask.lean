import Q484.Upper.PolyRegister
import Q484.Upper.LetterBlocks

namespace Q484.Upper
open Q484.Smooth Q484.Local Q484.Compression Q484.Corners
open scoped Classical Kronecker
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

private theorem phaseTranslation {G K C : Type} [Group G] [Field K] [Fintype G] [Fintype C]
    (χ : C → G →* Kˣ) (μ : C → K) (u b a : G) :
    jetFourierPhase χ μ (u*b) (u*a) = jetFourierPhase χ μ b a := by
  simp only [jetFourierPhase, Matrix.of_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, mul_inv_rev]
  have h := (χ c u).ne_zero
  field_simp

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

private theorem jetTranslation {σ G C R α K : Type} [Field K] [Group G] [Fintype G]
    [DecidableEq G] [Fintype C] [Fintype σ] [DecidableEq σ]
    [Fintype R] [DecidableEq R] [Fintype α] {d : ℕ}
    (full : Finset σ) (m L J : ℕ) (v : α → σ → K) (w : α → R → List (Fin d))
    (χ : C → G →* Kˣ) (μ : RetainedBox full m L → C → K) (u : G) :
    let e := Equiv.prodCongr (Equiv.prodCongr (Equiv.refl (RetainedBox full m L))
      (Equiv.mulLeft u)) (Equiv.refl (R → JetIndex d J))
    waveShear e (jetLetter full m L J v w χ μ) = jetLetter full m L J v w χ μ := by
  intro e
  have he (x : (RetainedBox full m L × G) × (R → JetIndex d J)) :
      e x = ((x.1.1, u * x.1.2), x.2) := rfl
  unfold jetLetter
  rw [← waveShear_mul]
  congr 1
  · ext i j
    simp only [waveShear, Matrix.submatrix_apply, finiteJetK, Matrix.of_apply,
      he, phaseTranslation]
  · apply seriesTranslation
    ext i j
    simp only [waveShear, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, he,
      mul_right_inj]

theorem polyRegister_mask {α β σ K G Λ : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Fintype σ] [DecidableEq σ] [Field K] [NumberField K]
    [Group G] [Fintype G] [DecidableEq G] [DecidableEq Λ] {d N : ℕ} [NeZero N]
    (full : Finset σ) (m L J : ℕ)
    (v : ↥(allSelections α (β × Fin d)) → σ → K)
    (χ : α × β → G → G →* Kˣ) (ζ : K)
    (q : α × β → G → Fin d → ZMod N)
    (l : Λ → ↥(allSelections α (β × Fin d)) → ZMod N)
    (π : Equiv.Perm (JetIndex d J × G)) (u : G)
    (hπ : ∀ j g, π (j,g) = (j,u*g)) :
    waveShear (polyRegister Λ (RetainedBox full m L) (α × β) π)
      (globalBlocks (fun x => globalJet full m L J v χ ζ q (l x))) =
      globalBlocks (fun x => globalJet full m L J v χ ζ q (l x)) := by
  ext i j
  have hh (x : Λ) := jetTranslation full m L J v (multiJetWord pattern) (multiCharacter χ)
    (fun _ g => ζ ^ (globalResidue (l x) (fun r => q r (g r))).val) (fun _ => u)
  simp only [waveShear, Matrix.submatrix_apply, globalBlocks, Matrix.blockDiagonal_apply,
    Prod.fst_swap, Prod.snd_swap, polyRegister, Equiv.coe_fn_mk, hπ]
  split
  · exact congrFun (congrFun (hh _) i.2) j.2
  · rfl

end Q484.Upper

