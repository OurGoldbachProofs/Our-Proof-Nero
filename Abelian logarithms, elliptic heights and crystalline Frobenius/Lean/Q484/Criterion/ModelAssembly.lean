import Q484.Criterion.ModelData
import Q484.Criterion.ModelDecomposition

namespace Q484.Criterion

open Polynomial

/-- Lines 4795–4808. Restrict the full tensor array to the output coordinates
used by buildTrace. The cost bounds apply to these restricted coordinates. -/
noncomputable def modelAssembly {J I L A : Type} [Fintype L] [Nonempty A]
    {d : ℕ} (v : Fin (d + 1) → ℂ) (hv : Function.Injective v)
    (hn : ∀ i, v i ≠ 0) (F : ℂ[X] →ₗ[ℂ] ℂ) (shift t : ℕ)
    (f : (Fin t → I) → ℂ[X]) (hf : ∀ x, (f x).natDegree ≤ d)
    (a : ℂ → L → ℂ) (T : ℂ → L → I → ℂ)
    (p : Fin (d + 1) × L → (Fin t → I) → ℂ[X])
    (he : ∀ z : ℂ, z ≠ 0 → ∀ x : Fin t → I,
      (f x).eval z = z ^ shift * ∑ l, a z l * ∏ j, T z l (x j))
    (hz : ∀ i l x, (p (i, l) x).eval 0 = ∏ j, T (v i) l (x j))
    (coord : J → Fin t → I) (Z : J → ℝ)
    (hZ : ∀ j, (Z j : ℂ) = F (f (coord j)))
    (e : Fin (d + 1) × L → ℕ)
    (hp : ∀ l j, (p l (coord j)).natDegree ≤ e l)
    (P : A → (J → ℂ) → ℝ) (z base overhead D : ℝ) (hD : 0 ≤ D)
    (main : ∀ b l, ∀ u : ℂ, u ≠ 0 → P b (fun j => (p l (coord j)).eval u) ≤ base)
    (power : ∀ b l, ∀ n : ℕ, 0 < n → ∀ w c : Fin (n * e l + 1) → ℂ,
      (∀ i, P b (fun j => (p l (coord j)).eval (w i)) ≤ base) →
      (∀ x : Fin n → J, (∏ j, (p l (coord (x j))).eval 0) =
        ∑ i, c i * ∏ j, (p l (coord (x j))).eval (w i)) →
      (n : ℝ) * P b (fun j => (p l (coord j)).eval 0) ≤
        n * base + D * Real.log ((n : ℝ) * e l + 1))
    (sumBound : ∀ b, ∀ S : Fin (d + 1) × L → J → ℂ, (∀ l, P b (S l) ≤ base) →
      P b (∑ k : Fin (d + 1) × L, (F (Lagrange.basis Finset.univ v k.1) * v k.1 ^ shift *
        a (v k.1) k.2) • S k) ≤ base + overhead)
    (value : z = ⨆ b, P b (fun j => (Z j : ℂ))) :
    ModelData J Z z base overhead where
  L := Fin (d + 1) × L
  A := A
  p := fun l j => p l (coord j)
  e := e
  hp := hp
  P := P
  D := D
  hD := hD
  main := main
  power := power
  c := fun k => F (Lagrange.basis Finset.univ v k.1) * v k.1 ^ shift * a (v k.1) k.2
  decomp := by
    funext j
    have h := congrFun (modelDecomposition v hv hn F shift t f hf a T p he hz) (coord j)
    simpa only [hZ, Finset.sum_apply, Pi.smul_apply] using h
  sumBound := sumBound
  value := value

end Q484.Criterion
