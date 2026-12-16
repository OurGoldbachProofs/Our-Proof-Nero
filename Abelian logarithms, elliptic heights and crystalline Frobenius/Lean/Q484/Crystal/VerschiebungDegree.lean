import Mathlib

namespace Q484.Crystal

/-- The family indexes separable isogenies from the inverse Frobenius
twists to E. The geometric input is a single Verschiebung factorization. -/
theorem verschiebung_degree {p : ℕ} (hp : p.Prime)
    (Sep : ℕ → ℕ → Prop)
    (step : ∀ n d, 0 < d → Sep n d → p ∣ d → Sep (n + 1) (d / p))
    {d : ℕ} (hd : 0 < d) (hγ : Sep 0 d) (hdiv : p ∣ d) :
    ∃ a r : ℕ, 0 < a ∧ 0 < r ∧ d = p ^ a * r ∧ ¬ p ∣ r ∧ Sep a r := by
  have aux (m : ℕ) (hm : 0 < m) (n : ℕ) (h : Sep n m) :
      ∃ a r : ℕ, 0 < r ∧ m = p ^ a * r ∧ ¬ p ∣ r ∧ Sep (n + a) r := by
    induction m using Nat.strong_induction_on generalizing n with
    | ind m ih =>
      by_cases hv : p ∣ m
      · have ht := Nat.div_lt_self hm hp.one_lt
        have hn := Nat.div_pos (Nat.le_of_dvd hm hv) hp.pos
        obtain ⟨a,r,hr,he,hp',hs⟩ := ih _ ht hn (n+1) (step n m hm h hv)
        refine ⟨a+1,r,hr,?_,hp',?_⟩
        · rw [pow_succ', mul_assoc, ← he, Nat.mul_div_cancel' hv]
        · rwa [show n + (a+1) = n+1+a by omega]
      · exact ⟨0,m,hm,by simp,hv,by simpa using h⟩
  obtain ⟨a,r,hr,he,hp',hs⟩ := aux d hd 0 hγ
  refine ⟨a,r,?_,hr,he,hp',by simpa using hs⟩
  by_contra! ha
  have haz : a = 0 := by omega
  rw [haz, pow_zero, one_mul] at he
  exact hp' (he ▸ hdiv)

end Q484.Crystal
