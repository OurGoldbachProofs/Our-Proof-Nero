import Q473Plus.QuotientTate

namespace Q473Plus

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {p : ℕ}

theorem tate_lift (f : X →+ Y) (sur : Function.Surjective f)
    (kill : ∀ x ∈ f.ker, p • x = 0) (div : ∀ x : X, ∃ z : X, p • z = x)
    (n : ℕ) (y : Y) (hy : p^n • y = 0) :
    ∃ a : quotientTate f p, f (a.val (n+1)) = y := by
  obtain ⟨x,hx,hker,hf⟩ := (quotient_level_lift f sur kill n y).mp hy
  choose d hd using div
  let a : ℕ → X := fun i => if i ≤ n+1 then p^(n+1-i) • x else d^[i-(n+1)] x
  have eq : a (n+1) = x := by simp [a]
  refine ⟨⟨a,?_,?_,?_⟩,(congrArg f eq).trans hf⟩
  · simpa [a] using hx
  · intro i
    by_cases h : i ≤ n
    · simp only [a,if_pos (show i+1 ≤ n+1 by omega),if_pos (show i ≤ n+1 by omega)]
      rw [← mul_smul,← pow_succ',show n+1-(i+1)+1 = n+1-i by omega]
    · have ht (j : ℕ) (hj : n+1 ≤ j) : a j = d^[j-(n+1)] x := by
        rcases hj.eq_or_lt with e|e
        · subst j
          simp [eq]
        · exact if_neg (not_le.mpr e)
      rw [ht i (by omega),ht (i+1) (by omega),show i+1-(n+1) = i-(n+1)+1 by omega,
        Function.iterate_succ_apply',hd]
  · change f (a 1) = 0
    simp only [a,if_pos (show 1 ≤ n+1 by omega),Nat.add_sub_cancel]
    exact hker

end Q473Plus

