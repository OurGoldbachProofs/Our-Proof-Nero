import Q484.Spectral.GaugeChain

namespace Q484.OnePlaceFull
open Q484.Spectral

variable {I J U V σ : Type*} [Fintype I] [DecidableEq I] [Fintype J]

theorem chain_star (D : ℕ → Matrix I I σ) (P : ℕ → Matrix I J σ)
    (Q : ℕ → Matrix J I σ) (R : Matrix I V σ) (A : Matrix U I σ)
    (z : σ → ℂ) (n : ℕ) (a : U) (b : V) :
    (A.map (fun i => star (z i)) * gaugeProduct (fun i =>
      (D i).map (fun k => star (z k)) + (P i).map (fun k => star (z k)) *
      (Q i).map (fun k => star (z k))) n * R.map (fun i => star (z i))) a b =
      star ((A.map z * gaugeProduct (fun i =>
        (D i).map z + (P i).map z * (Q i).map z) n * R.map z) a b) := by
  have h (m : ℕ) (x y : I) :
      gaugeProduct (fun i =>
        (D i).map (fun k => star (z k)) + (P i).map (fun k => star (z k)) *
        (Q i).map (fun k => star (z k))) m x y =
      star (gaugeProduct (fun i =>
        (D i).map z + (P i).map z * (Q i).map z) m x y) := by
    induction m generalizing x y with
    | zero => by_cases hxy : x = y <;> simp [gaugeProduct, Matrix.one_apply, hxy]
    | succ m ih =>
      simp only [gaugeProduct, Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply,
        ih, star_sum, star_add, star_mul, mul_comm]
  simp only [Matrix.mul_apply, Matrix.map_apply, h, star_sum, star_mul, mul_comm]

#print axioms chain_star

end Q484.OnePlaceFull
