import Q484.General.DiscardRank
import Q484.General.WeightedWordEval

namespace Q484.General
open Q484.Smooth MvPolynomial

theorem mixed_discard_rank {Ξ Ω ι F K X W I D T : Type} [Field F] [Field K]
    [Fintype X] [DecidableEq X] [DecidableEq I] (σ : F →+* K)
    (Z : Ω → Matrix X X F) (V : Ω → Matrix X X K)
    (S : Finset ι) (f : Ξ → ι → Ω) (weight : Ξ → ι → MvPolynomial W F)
    (origin : W → F) (rows : Finset D) (idx : X ≃ I × ↥rows) (bad : Finset I)
    (digitsOf : T → ℤ → List Ξ) (u : T → ℕ → ℤ) (x : ℝ) (len : ℕ)
    (hlen : ∀ t j, j ∈ waveIndices x → (digitsOf t (u t j)).length ≤ len)
    (agree : ∀ l y, (idx y).1 ∉ bad → ∀ z, σ (Z l y z) = V l y z) :
    let letters := fun q => ∑ j ∈ S, weight q j • (Z (f q j)).map C
    let removed := fun q => ∑ j ∈ S, σ (eval origin (weight q j)) • V (f q j)
    ∀ t j, j ∈ waveIndices x →
      ((((digitsOf t (u t j)).map letters).prod.map (eval origin)).map σ -
        ((digitsOf t (u t j)).map removed).prod).rank ≤ len * (bad.card * rows.card) := by
  intro letters removed
  let P := fun q => ∑ j ∈ S, eval origin (weight q j) • Z (f q j)
  let B := (bad ×ˢ (Finset.univ (α := ↥rows))).map idx.symm.toEmbedding
  have hb : B.card = bad.card * rows.card := by simp [B]
  have h := discard_rank σ P removed digitsOf u x (len * (bad.card * rows.card))
    (fun _ => B) (by
      intro t j hj q hq y hy z
      have hn : (idx y).1 ∉ bad := fun h => hy (Finset.mem_map.mpr ⟨idx y,
        Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩,idx.symm_apply_apply y⟩)
      simp only [P, removed, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul]
      exact Finset.sum_congr rfl fun i _ => congrArg (fun a => σ (eval origin (weight q i)) * a)
        (agree (f q i) y hn z)) (by
      intro t j hj
      have aux (v : List Ξ) : (v.map fun _ => B.card).sum = v.length * (bad.card * rows.card) := by
        induction v with
        | nil => simp
        | cons a v ih =>
          rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul,add_comm B.card,hb]
      rw [aux]
      exact Nat.mul_le_mul_right _ (hlen t j hj))
  intro t j hj
  unfold letters
  rw [weighted_word_eval]
  exact h t j hj
end Q484.General

