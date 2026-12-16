import Q473Plus.Exact.RealizationLayers
import Q473Plus.Exact.ProductWords

namespace Q473Plus.Exact.Words
open Q473Plus.Lie
open scoped commutatorElement

variable {p n : ℕ} [Fact p.Prime]
    {G I J : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem matrix_jacobi {R : Type*} [CommRing R] (x y z : Matrix (Fin n) (Fin n) R) :
    matrixBracket R n x (matrixBracket R n y z) =
      matrixBracket R n (matrixBracket R n x y) z +
      matrixBracket R n y (matrixBracket R n x z) := by
  simp only [matrixBracket_apply,mul_sub,sub_mul,mul_assoc]
  abel

theorem weight_derived (r : ℕ) (hn : 3 ≤ n) (odd : Odd n)
    (cop : Nat.Coprime r n) (hr : 30*n ≤ r)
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
    (h : ℕ) :
    Submodule.span ℤ_[p] (log '' (H h : Set G)) = weightSL (p : ℤ_[p]) n (r*2^h) := by
  induction h with
  | zero => simpa using base
  | succ h ih =>
    have eq : layer (matrixBracket ℤ_[p] n) (weightSL (p : ℤ_[p]) n (r*2^h)) 1 =
        weightSL (p : ℤ_[p]) n (r*2^(h+1)) := by
      rw [← weight_layers _ r hn odd cop h]
      exact weight_layers _ r hn odd cop (h+1)
    have depth : 30*n ≤ r*2^h := hr.trans (Nat.le_mul_of_pos_right r (by positivity))
    have power := weight_power (p : ℤ_[p]) (NeZero.ne _) _ depth
    have fg : (weightSL (p : ℤ_[p]) n (r*2^h)).FG := IsNoetherian.noetherian _
    rw [step,← eq]
    refine padicDerivedFromWords _ _ matrix_jacobi power log (H h) fg ih cont one inv ?_ (comm h)
    intro x y hx hy
    obtain ⟨t,f,half,sum,words⟩ := prod h x y (eq ▸ hx) (eq ▸ hy)
    exact productWords _ _ fg matrix_jacobi power _ _ _ t hx hy half f sum words

end Q473Plus.Exact.Words
