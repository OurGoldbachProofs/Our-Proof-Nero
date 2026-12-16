import Q473Plus.Exact.LeadingBase
import Q473Plus.Surface.WeightedErrorImage
import Q473Plus.WordPair
import Q473Plus.BlockDifferences
namespace Q473Plus.Exact.Words
open Matrix Q473Plus.Surface
variable {p n t : ℕ} [Fact p.Prime]

theorem leading_action (hn : 0 < n)
    {g : blockGSp ℤ_[p] n} {X : Matrix (Fin n) (Fin n) ℤ_[p]}
    (hg : leadingTerm (blockGSp ℤ_[p] n).subtype n signedWeight t (8*n) g
      (lieBlocks ℤ_[p] n X)) (x : (Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) :
    ∃ e, wordAction ℤ_[p] n g.val.val x - x - blockLie X x = p^(t/n+3) • e := by
  have ht : n*(t/n+3)+2*n ≤ t+8*n := by
    rw [Nat.mul_add]
    have := Nat.mul_div_le t n
    omega
  obtain ⟨u,hu⟩ := weightedError_mulVec hn signed_bound ht hg.2 ((wordPair ℤ_[p] n).symm x)
  have eq := congrArg (wordPair ℤ_[p] n) hu
  rw [Matrix.sub_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,map_sub,map_sub,
    AddEquiv.apply_symm_apply,← Nat.cast_pow,Nat.cast_smul_eq_nsmul,map_nsmul] at eq
  have e : wordAction ℤ_[p] n (lieBlocks ℤ_[p] n X) x = blockLie X x := by
    rw [show lieBlocks ℤ_[p] n X = fromBlocks X 0 0 (-X.transpose) from rfl,
      wordAction_blocks,neg_mulVec]
    rfl
  refine ⟨wordPair ℤ_[p] n u,?_⟩
  rw [← e]
  exact eq

theorem leading_symplectic (p : ℕ) [Fact p.Prime] (hn : 3 ≤ n) (odd : Odd n)
    (cop : Nat.Coprime t n) (ht : 30*n ≤ t) :
    ∃ U : Subgroup (blockGSp ℤ_[p] n), IsOpen (U : Set (blockGSp ℤ_[p] n)) ∧
      ∀ h, realizesLayer (blockGSp ℤ_[p] n).subtype n signedWeight (t*2^h) (8*n)
        (lieBlocks ℤ_[p] n) (weightSL (p : ℤ_[p]) n (t*2^h))
        ((Subgroup.derivedSeries U h).map U.subtype) := by
  have hd : 8*n ≤ t := by omega
  let U := leadingGroup (blockGSp ℤ_[p] n).subtype n signedWeight t (8*n) hd
    (lieBlocks ℤ_[p] n) (weightSL (p : ℤ_[p]) n t)
  refine ⟨U,leading_open continuous_subtype_val hd _,?_⟩
  have a : realizesLayer (blockGSp ℤ_[p] n).subtype n signedWeight t (8*n)
      (lieBlocks ℤ_[p] n) (weightSL (p : ℤ_[p]) n t) U := by
    refine ⟨fun _ h => h,?_⟩
    intro X hx
    obtain ⟨g,hg⟩ := leading_base (by omega) ht X hx
    exact ⟨g,⟨X,hx,hg⟩,hg⟩
  exact weighted_iterate a hd hn odd cop lieBlocks_bracket
end Q473Plus.Exact.Words
