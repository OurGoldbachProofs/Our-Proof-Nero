import Q484.Signed.LocalKummerTate

namespace Q484.Signed

/-- Descend the compatible finite-layer Tate pairings along an inverse system
in the first variable and a direct limit in the second. The maps into the
direct limit may have kernels. -/
theorem tateLimitPairing {J H : Type*} [AddCommGroup J] [AddCommGroup H]
    {U V : ℕ → Type*} [∀ n, AddCommGroup (U n)] [∀ n, AddCommGroup (V n)]
    (up : ∀ n m, n ≤ m → U n →+ U m) (down : ∀ n m, n ≤ m → V m →+ V n)
    (proj : ∀ n, J →+ V n) (inc : ∀ n, U n →+ H)
    (pairLayer : ∀ n, V n →+ U n →+ AddCircle (1 : ℚ))
    (adj : ∀ n m h v u, pairLayer m v (up n m h u) = pairLayer n (down n m h v) u)
    (compat : ∀ n m h j, down n m h (proj m j) = proj n j)
    (coherent : ∀ n m h u, inc m (up n m h u) = inc n u)
    (cover : ∀ x, ∃ n u, inc n u = x)
    (eventual : ∀ n m u v, inc n u = inc m v →
      ∃ k, ∃ hn : n ≤ k, ∃ hm : m ≤ k, up n k hn u = up m k hm v) :
    ∃ tate : J →+ H →+ AddCircle (1 : ℚ),
      ∀ n j u, tate j (inc n u) = pairLayer n (proj n j) u := by
  have representatives := cover
  choose level rep hrep using representatives
  let value (j : J) (x : H) := pairLayer (level x) (proj (level x) j) (rep x)
  have eval (n : ℕ) (j : J) (u : U n) : value j (inc n u) = pairLayer n (proj n j) u := by
    obtain ⟨k, ha, hb, he⟩ := eventual _ n _ u (hrep (inc n u))
    have eq := congrArg (pairLayer k (proj k j)) he
    rw [adj, adj, compat, compat] at eq
    exact eq
  have add (j : J) (x y : H) : value j (x + y) = value j x + value j y := by
    obtain ⟨n, u, rfl⟩ := cover x
    obtain ⟨m, v, rfl⟩ := cover y
    rw [← coherent n (max n m) (le_max_left _ _) u,
      ← coherent m (max n m) (le_max_right _ _) v, ← map_add, eval, eval, eval, map_add]
  let row (j : J) : H →+ AddCircle (1 : ℚ) :=
    { toFun := value j
      map_zero' := by
        have hz := add j 0 0
        rw [zero_add] at hz
        exact (add_left_cancel (show value j 0 + value j 0 = value j 0 + 0 by
          rw [add_zero]; exact hz.symm))
      map_add' := add j }
  refine ⟨{ toFun := row, map_zero' := ?_, map_add' := ?_ }, eval⟩
  · apply AddMonoidHom.ext
    intro x
    change value 0 x = 0
    simp [value]
  · intro j k
    apply AddMonoidHom.ext
    intro x
    change value (j + k) x = value j x + value k x
    simp [value]

/-- Local restriction to the infinite layer realizes the finite-layer
evaluation required by localKummerTate. -/
theorem tateLimit_restriction {G M J H W : Type*} [Group G] [AddCommGroup M]
    [DistribMulAction G M] [AddCommGroup J] [AddCommGroup H] [AddCommGroup W]
    (N : Subgroup G) (S : AddSubgroup ((G → M) ⧸ (signedCoboundary G M).range))
    {U V : ℕ → Type*} [∀ n, AddCommGroup (U n)] [∀ n, AddCommGroup (V n)]
    (proj : ∀ n, J →+ V n) (inc : ∀ n, U n →+ W)
    (pairLayer : ∀ n, V n →+ U n →+ AddCircle (1 : ℚ))
    (tate : J →+ W →+ AddCircle (1 : ℚ))
    (ht : ∀ n j u, tate j (inc n u) = pairLayer n (proj n j) u)
    (loc : (G → M) → H) (locInf : (N → M) → W) (res : ∀ n, H →+ U n)
    (hr : ∀ c : G → M, QuotientAddGroup.mk c ∈ S →
      ∃ n, locInf (fun k : N => c k) = inc n (res n (loc c))) :
    ∀ c : G → M, QuotientAddGroup.mk c ∈ S → ∀ j, ∃ n,
      tate j (locInf (fun k : N => c k)) = pairLayer n (proj n j) (res n (loc c)) := by
  intro c hc j
  obtain ⟨n, hn⟩ := hr c hc
  exact ⟨n, by rw [hn, ht]⟩

end Q484.Signed
