import Q484.Crystal.LevelComparison

namespace Q484.Crystal

variable {R : Type*} [CommRing R]
  {M N : ℕ → Type*} [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
  [∀ n, AddCommGroup (N n)] [∀ n, Module R (N n)]

/-- For a tower of degree-zero differentials, surjectivity on H⁰
removes the obstruction to choosing compatible primitives. -/
theorem lift_boundaries (r : ∀ n, M (n+1) →ₗ[R] M n) (s : ∀ n, N (n+1) →ₗ[R] N n)
    (d : ∀ n, M n →ₗ[R] N n) (comm : ∀ n x, s n (d (n+1) x) = d n (r n x))
    (lift : ∀ n x, d n x = 0 → ∃ y, d (n+1) y = 0 ∧ r n y = x)
    (z : compatibleLevels s) (h : ∀ n, ∃ x, d n x = z.val n) :
    ∃ x : compatibleLevels r, ∀ n, d n (x.val n) = z.val n := by
  classical
  let F (n : ℕ) := {x : M n // d n x = z.val n}
  have step (n : ℕ) (x : F n) : ∃ y : F (n+1), r n y.val = x.val := by
    obtain ⟨b, hb⟩ := h (n+1)
    have hk : d n (r n b - x.val) = 0 := by
      rw [map_sub, ← comm, hb, z.property n, x.property, sub_self]
    obtain ⟨a, ha, hr⟩ := lift n _ hk
    exact ⟨⟨b-a, by rw [map_sub, hb, ha, sub_zero]⟩, by
      change r n (b-a) = x.val
      rw [map_sub, hr, sub_sub_cancel]⟩
  let x : ∀ n, F n := Nat.rec (motive := F) ⟨(h 0).choose, (h 0).choose_spec⟩
    (fun n v => (step n v).choose)
  exact ⟨⟨fun n => (x n).val, fun n => (step n (x n)).choose_spec⟩, fun n => (x n).property⟩


/-- Compatible classes have compatible representatives if the reduction
on cochains in degree zero is onto. -/
theorem lift_representatives (r : ∀ n, M (n+1) →ₗ[R] M n) (s : ∀ n, N (n+1) →ₗ[R] N n)
    (d : ∀ n, M n →ₗ[R] N n) (comm : ∀ n x, s n (d (n+1) x) = d n (r n x))
    (lift : ∀ n, Function.Surjective (r n))
    (z : ∀ n, N n) (h : ∀ n, ∃ b, s n (z (n+1)) - z n = d n b) :
    ∃ y : compatibleLevels s, ∀ n, ∃ a, y.val n = z n - d n a := by
  classical
  choose b hb using h
  let a : ∀ n, M n := Nat.rec (motive := M) 0
    (fun n v => (lift n (b n + v)).choose)
  have ha (n : ℕ) : r n (a (n+1)) = b n + a n := (lift n (b n + a n)).choose_spec
  refine ⟨⟨fun n => z n - d n (a n), ?_⟩, fun n => ⟨a n, rfl⟩⟩
  intro n
  change s n (z (n+1) - d (n+1) (a (n+1))) = z n - d n (a n)
  rw [map_sub, comm, ha, map_add, ← hb]
  abel

end Q484.Crystal
