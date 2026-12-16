import Q484.Signed.TateLimit

namespace Q484.Signed
noncomputable section

variable {U : ℕ → Type*} [∀ n, AddCommGroup (U n)]
  (up : ∀ n m, n ≤ m → U n →+ U m) [DirectedSystem U (up · · ·)]

def tateInc (n : ℕ) : U n →+ DirectLimit U up where
  toFun u := ⟦⟨n,u⟩⟧
  map_zero' := (DirectLimit.zero_def n).symm
  map_add' _ _ := (DirectLimit.add_def ..).symm

theorem tateInc_coherent (n m : ℕ) (h : n ≤ m) (u : U n) :
    tateInc up m (up n m h u) = tateInc up n u :=
  DirectLimit.mk_apply n m u h

theorem tateInc_cover (x : DirectLimit U up) : ∃ n u, tateInc up n u = x := by
  obtain ⟨n,u,rfl⟩ := DirectLimit.exists_eq_mk up x
  exact ⟨n,u,rfl⟩

theorem tateInc_eventual (n m : ℕ) (u : U n) (v : U m)
    (h : tateInc up n u = tateInc up m v) :
    ∃ k, ∃ hn : n ≤ k, ∃ hm : m ≤ k, up n k hn u = up m k hm v := by
  change (⟦⟨n,u⟩⟧ : DirectLimit U up) = ⟦⟨m,v⟩⟧ at h
  exact Quotient.exact h

theorem tateDirectPairing {J : Type*} [AddCommGroup J]
    {V : ℕ → Type*} [∀ n, AddCommGroup (V n)]
    (down : ∀ n m, n ≤ m → V m →+ V n) (proj : ∀ n, J →+ V n)
    (pairLayer : ∀ n, V n →+ U n →+ AddCircle (1 : ℚ))
    (adj : ∀ n m h v u, pairLayer m v (up n m h u) = pairLayer n (down n m h v) u)
    (compat : ∀ n m h j, down n m h (proj m j) = proj n j) :
    ∃ tate : J →+ DirectLimit U up →+ AddCircle (1 : ℚ),
      ∀ n j u, tate j (tateInc up n u) = pairLayer n (proj n j) u :=
  tateLimitPairing up down proj (tateInc up) pairLayer adj compat
    (tateInc_coherent up) (tateInc_cover up) (tateInc_eventual up)

end
end Q484.Signed
