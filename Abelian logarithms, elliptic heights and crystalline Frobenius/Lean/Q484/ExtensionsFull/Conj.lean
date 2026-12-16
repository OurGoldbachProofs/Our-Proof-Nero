import Q484.Criterion.RegisterModel
import Q484.General.JointBlockDifference

namespace Q484.ExtensionsFull
open Q484.General Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Matrix

private theorem conjProd {I J K : Type} [Fintype J]
    (A : Matrix I J ℂ) (B : Matrix J K ℂ) :
    (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

private theorem conjGauge {I : Type} [Fintype I] [DecidableEq I]
    (A : ℕ → Matrix I I ℂ) (n : ℕ) :
    (gaugeProduct A n).map (starRingEnd ℂ) =
      gaugeProduct (fun i => (A i).map (starRingEnd ℂ)) n := by
  induction n with
  | zero =>
    ext i j
    simp [gaugeProduct, Matrix.one_apply, apply_ite]
  | succ n ih => rw [gaugeProduct, conjProd, ih, gaugeProduct]

variable {Core Rep : Type} [Fintype Core] [DecidableEq Core] [Fintype Rep] [DecidableEq Rep]
  {H m N s copies digits width : ℕ} {entryBound budget tolerance : ℝ}

private theorem conjLetter (b : Fin copies → Matrix Core Core ℂ)
    (E : Matrix (Fin copies × (Rep × Core)) (Fin copies × (Rep × Core)) ℂ) :
    (assignedBlocks (repeatedInput Rep b) + E).map (starRingEnd ℂ) =
      assignedBlocks (repeatedInput Rep (fun k => (b k).map (starRingEnd ℂ))) +
        E.map (starRingEnd ℂ) := by
  ext x y
  simp [assignedBlocks, repeatedInput, Matrix.kronecker_apply, Matrix.one_apply, apply_ite]

set_option maxHeartbeats 1000000 in
theorem registerModel_conj
    {sample : Matrix (sliceWords m s × sliceEndpoint H m N s) (sliceEndpoint H m N s) ℂ}
    (h : RegisterModel Core Rep H m N s copies digits width entryBound budget tolerance sample) :
    RegisterModel Core Rep H m N s copies digits width entryBound budget tolerance
      (sample.map (starRingEnd ℂ)) := by
  obtain ⟨B,E,R,L,M,hB,hE,he,hR,hL,ht,hm⟩ := h
  refine ⟨fun i b k => (B i b k).map (starRingEnd ℂ),
    fun i b => (E i b).map (starRingEnd ℂ), R.map (starRingEnd ℂ),
    L.map (starRingEnd ℂ), M.map (starRingEnd ℂ), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i b k x y
    simpa [EntryRange] using hB i b k x y
  · intro i b
    have hr := rank_map_lower (starRingEnd ℂ) ((E i b).map (starRingEnd ℂ))
    have hd : ((E i b).map (starRingEnd ℂ)).map (starRingEnd ℂ) = E i b := by
      ext x y
      simp
    rw [hd] at hr
    exact hr.trans (hE i b)
  · intro i b x y
    simpa using he i b x y
  · intro x y
    simpa [EntryRange] using hR x y
  · intro x y
    simpa [EntryRange] using hL x y
  · intro x y
    simpa only [Matrix.map_apply, ← map_sub, Complex.norm_conj] using ht x y
  · intro j
    have hj {I J : Type} (A : Matrix I J ℂ) (x : I) (y : J) :
        starRingEnd ℂ (A x y) = A.map (starRingEnd ℂ) x y := rfl
    have eq := congrArg (starRingEnd ℂ) (hm j)
    simp only [hj, conjProd, conjGauge, conjLetter] at eq
    exact eq

end Q484.ExtensionsFull
