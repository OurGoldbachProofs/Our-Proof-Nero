import Q484.Signed.SelmerSignedGroup

namespace Q484.Signed

variable {U V : ℕ → Type*} [∀ n, AddCommGroup (U n)] [∀ n, AddCommGroup (V n)]
    {J R : Type*} [AddCommGroup J] [SMul R J]

theorem cyclotomic_layer_tate (p : ℕ) [Fact p.Prime]
    (up : ∀ n m, n ≤ m → U n →+ U m) [DirectedSystem U (up · · ·)]
    (down : ∀ n, V (n+1) →+ V n) (proj : ∀ n, J →+ V n)
    (f : ∀ n, V n →+ U n →+ ZMod (p ^ n))
    (adj : ∀ n t u, f (n+1) t (up n (n+1) (Nat.le_succ n) u) =
      ↑(p * (f n (down n t) u).val))
    (compat : ∀ n j, down n (proj (n+1) j) = proj n j)
    (a : R) (b bγ : DirectLimit U up) (n : ℕ) (u uγ : U n)
    (hb : tateInc up n u = b) (hγ : tateInc up n uγ = bγ)
    (matchPair : ∀ j, f n (proj n j) uγ = f n (proj n (a • j)) u) :
    ∀ j, (selmerSignedPairing p up down proj f adj compat).choose j bγ =
      (selmerSignedPairing p up down proj f adj compat).choose (a • j) b := by
  intro j
  have eval := (selmerSignedPairing p up down proj f adj compat).choose_spec
  rw [← hb, ← hγ, eval, eval, matchPair j]

end Q484.Signed
