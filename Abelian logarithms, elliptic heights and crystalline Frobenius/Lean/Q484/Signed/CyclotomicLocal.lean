import Q484.Signed.CyclotomicLayer
import Q484.Signed.KummerRationalPlaces

namespace Q484.Signed

/-- The local field obtained by adjoining all p^(n+1)-st roots contains
the completion of the n-th layer of the cyclotomic ℤp-extension.
Only this inclusion is needed to use Sprung, Lemma 2.3. -/
theorem cyclotomic_local_mem (p : ℕ) [Fact p.Prime] (pl : RationalLocalData)
    (v : RationalPlace) (n : ℕ) (g : rationalLocalGroup v)
    (h : ∀ z : rationalLocalClosure v, z^(p^(n+1)) = 1 → g z = z) :
    g ∈ (cyclotomicLayer p n).comap (pl.res v) := by
  intro x hx
  have fix : pl.res v g x = x := by
    apply (pl.emb v).injective
    change pl.emb v ((pl.res v g) x) = pl.emb v x
    rw [pl.comm]
    exact h _ (by rw [← map_pow,hx,map_one])
  suffices ∀ k : ℕ, (pl.res v g ^ k) x = x from this _
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ']
    exact (congrArg (pl.res v g) ih).trans fix

end Q484.Signed
