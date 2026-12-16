import Q484.Signed.TateDirect

namespace Q484.Signed

variable {D L P : Type*} [Group D] [AddCommGroup L] [DistribMulAction D L]
  [AddCommGroup P] {U : ℕ → Type*} [∀ n, AddCommGroup (U n)]
  (up : ∀ n m, n ≤ m → U n →+ U m) [DirectedSystem U (up · · ·)]

/-- A finite-layer class represented by the coboundary of a division point.
The transition rule involves only multiplication by p on the point. -/
theorem kummer_layer_transition (p : ℕ) (point : P →+ L)
    (fixed : ∀ (x : P) (g : D), g • point x = point x)
    (divide : ∀ n : ℕ, ∀ x, ∃ y : L, p ^ n • y = point x)
    (resK : ∀ n, P →+ U n) (repr : ∀ n, (D → L) → U n)
    (hz : repr 0 0 = 0)
    (rep : ∀ n x y, p ^ (n : ℕ) • y = point x →
      resK n x = repr n (fun g => g • y - y))
    (step : ∀ n (c : D → L), (∀ g, p ^ (n+1) • c g = 0) →
      (∀ g h, c (g*h) = c g + g • c h) →
      (∃ y, ∀ g, c g = g • y - y) →
      p • repr (n+1) c = up n (n+1) (Nat.le_succ n) (repr n (fun g => p • c g))) :
    (∀ x, resK 0 x = 0) ∧
    ∀ n x, p • resK (n+1) x = up n (n+1) (Nat.le_succ n) (resK n x) := by
  constructor
  · intro x
    rw [rep 0 x (point x) (by simp)]
    have he : (fun g : D => g • point x - point x) = 0 := by funext g; exact sub_eq_zero.mpr (fixed x g)
    rw [he,hz]
  intro n x
  obtain ⟨y,hy⟩ := divide (n+1) x
  have hy' : p ^ n • p • y = point x := by rw [← mul_smul,← pow_succ,hy]
  rw [rep _ x y hy,rep _ x _ hy']
  have coc (g h : D) : (g*h) • y - y = (g • y - y) + g • (h • y - y) := by
    rw [mul_smul,smul_sub]
    abel
  have tors (g : D) : p ^ (n+1) • (g • y - y) = 0 := by
    rw [smul_sub,smul_comm (p ^ (n+1)) g,hy,fixed,sub_self]
  rw [step n _ tors coc ⟨y,fun _ => rfl⟩]
  have he : (fun g : D => p • (g • y - y)) = fun g : D => g • (p • y) - p • y := by
    funext g
    rw [smul_sub,smul_comm p g]
  rw [he]

end Q484.Signed
