import Q473Plus.Effect.LatticeGlue
import Q473Plus.Effect.FiniteReduction
import Q473Plus.Effect.IntegralSection

namespace Q473Plus.Effect.LargeGap

open Overlattices FiniteReduction TraceDual LatticeGlue

/-- Recover the original lattice from the multiplication table, the
two smaller modules in direct-sum coordinates and an additive section. -/
theorem complete {R ι L V : Type*} [Ring R] [Fintype ι] [DecidableEq ι]
    [AddCommGroup L] [AddCommGroup V] [Module R L] [Module R V]
    (b : ι → R) (tr : R →+ ℤ)
    (expansion : ∀ x : R, ∃ c : ι → ℤ, x = ∑ i, c i • b i)
    (cyclic : ∀ x y, tr (x * y) = tr (y * x))
    (Δ : ℕ) [NeZero Δ] (hd : (gram b tr).det.natAbs = Δ)
    (coeff : ι → ι → ι → ℤ)
    (mult : ∀ j i, b j * b i = ∑ k, coeff j k i • b k)
    (regular : ∀ j, tr (b j) = ∑ i, coeff j i i)
    (π : L →ₗ[R] V) (t : V →+ L) (ht : ∀ v, π (t v) = v)
    (hinj : Function.Injective (fun x : L => Δ • x))
    {r : ℕ} (coords : (LinearMap.ker π × V) ≃+ (Fin r → ℤ))
    (T : ι → Matrix (Fin r) (Fin r) ℤ)
    (hT : ∀ i z, coords (b i • z) = (T i).mulVec (coords z)) :
    ∃ u, ∃ hu : u ∈ candidates (fun i => action Δ (T i)),
      ∃ j : L →ₗ[R] (LinearMap.ker π × V), Function.Injective j ∧
        (subgroup _ u hu).comap (reduce Δ coords) = j.toAddMonoidHom.range := by
  have hn : (gram b tr).det ≠ 0 := by
    intro h
    exact NeZero.ne Δ (by rw [← hd, h]; rfl)
  obtain ⟨s, hs⟩ := integralSection b tr expansion cyclic hn coeff mult regular π t ht
  rw [hd] at hs
  obtain ⟨u, hu, he⟩ := recover π s Δ hs (reduce Δ coords) (kernel Δ coords)
    b (fun i => action Δ (T i)) (fun i => compatible Δ coords (fun z => b i • z) (T i) (hT i))
  exact ⟨u, hu, embed π s Δ hs, injective π s Δ hs hinj, he⟩

end Q473Plus.Effect.LargeGap
