import Q473Plus.Exact.RealizationDerived
import Q473Plus.Exact.RealizationIndices

namespace Q473Plus.Exact.Words
open scoped commutatorElement

variable {n : ℕ} {G I J : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem derived_word (p : ℕ) [Fact p.Prime] {w : ℕ → ℕ} {q r u : ℕ}
    (bits : ∀ i, w i ≤ 1) (period : ∀ i, w (i + q) = w i) (hq : 0 < q)
    (cop : Nat.Coprime u n) (hu : 0 < u) (hun : u < n) (hr : r % n = u)
    (frac : block w 0 q * n = (2 ^ q - 1) * u) (large : 30*n ≤ r)
    (log : G → Matrix (Fin n) (Fin n) ℤ_[p])
    (cont : Continuous log) (one : log 1 = 0) (inv : ∀ x, log x⁻¹ = -log x)
    (H : ℕ → Subgroup G)
    (step : ∀ h, H (h+1) = (⁅H h,H h⁆ : Subgroup G).topologicalClosure)
    (base : Submodule.span ℤ_[p] (log '' (H 0 : Set G)) = weightSL (p : ℤ_[p]) n r)
    (prod : ∀ h x y, log x ∈ weightSL (p : ℤ_[p]) n (r*2^(h+1)) →
      log y ∈ weightSL (p : ℤ_[p]) n (r*2^(h+1)) →
      ∃ (t : Matrix (Fin n) (Fin n) ℤ_[p]) (f : I → Matrix (Fin n) (Fin n) ℤ_[p]),
        (2 : ℤ_[p]) • t = matrixBracket ℤ_[p] n (log x) (log y) ∧
        HasSum f (log (x*y) - (log x + log y) - t) ∧
        ∀ i, higherWord (matrixBracket ℤ_[p] n) p (weightSL (p : ℤ_[p]) n (r*2^h)) 0 (f i))
    (comm : ∀ h, ∀ x ∈ H h, ∀ y ∈ H h, ∃ f : J → Matrix (Fin n) (Fin n) ℤ_[p],
      HasSum f (log ⁅x,y⁆ - matrixBracket ℤ_[p] n (log x) (log y)) ∧
      ∀ j, higherWord (matrixBracket ℤ_[p] n) p (weightSL (p : ℤ_[p]) n (r*2^h)) 0 (f j))
    :
    ∃ first last middle : Fin n,
      first.val = 0 ∧ last.val = n - 1 ∧ middle.val = (n + 1) / 2 - 1 ∧
      ∀ h : ℕ, (matrixImages (Submodule.span ℤ_[p] (log '' (H h : Set G))) ⊤).index = p ^ (2*r*2^h) ∧
      (matrixImages (Submodule.span ℤ_[p] (log '' (H h : Set G))) ((planeMap first last middle).range.comap (residueReduction p n))).relIndex
        ((planeMap first last middle).range.comap (residueReduction p n)) =
        p ^ (2*r*2^h - (2*n-2) + w h) := by
  obtain ⟨odd,hn⟩ := denominator hq hu hun cop frac
  have cr : Nat.Coprime r n := by
    simpa using depth_coprime odd cop hr 0
  exact matrix_word p bits period hq cop hu hun hr frac (by omega) _
    (weight_derived r hn odd cr large log cont one inv H step base prod comm)

end Q473Plus.Exact.Words
