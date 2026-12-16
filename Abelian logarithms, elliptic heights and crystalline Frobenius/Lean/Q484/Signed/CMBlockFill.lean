import Q484.Height.PairGrid

namespace Q484.Signed
open Q484.Height Q484.Crystal

theorem cm_block_fill {I K : Type} (ι : I → Type) [LinearOrder (Σ i, ι i)]
    (f : ∀ i, ι i → ι i → K) (hf : ∀ i a b, f i a b = f i b a)
    (mixed : PairIndex (Σ i, ι i) → K) :
    ∃ z : PairIndex (Σ i, ι i) → K,
      (∀ i (a b : ι i), z ((pairIndexEquiv (Σ i, ι i)).symm s(⟨i,a⟩,⟨i,b⟩)) = f i a b) ∧
      ∀ e, e.val.1.1 ≠ e.val.2.1 → z e = mixed e := by
  classical
  let fill (x y : Σ i, ι i) (k : K) : K :=
    if h : x.1 = y.1 then f x.1 x.2 (h.symm ▸ y.2) else k
  have same (i : I) (a b : ι i) (k : K) : fill ⟨i,a⟩ ⟨i,b⟩ k = f i a b := by
    simp [fill]
  refine ⟨fun e => fill e.val.1 e.val.2 (mixed e), ?_, ?_⟩
  · intro i a b
    let e := (pairIndexEquiv (Σ i, ι i)).symm s(⟨i,a⟩,⟨i,b⟩)
    have he : s(e.val.1,e.val.2) = s(⟨i,a⟩,⟨i,b⟩) :=
      (pairIndexEquiv (Σ i, ι i)).apply_symm_apply _
    change fill e.val.1 e.val.2 (mixed e) = f i a b
    rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₁,h₂,same]
    · rw [h₁,h₂,same,hf i b a]
  · intro e h
    change fill e.val.1 e.val.2 (mixed e) = mixed e
    simp [fill,h]

end Q484.Signed
