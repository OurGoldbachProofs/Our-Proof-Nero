import Q473Plus.Lie.ScaleRows
import Q473Plus.Lie.ScaleNorm
namespace Q473Plus.Lie.Grid.Tensors
open Q473Plus.Effect.Atlas

theorem norm_equations {σ S K : Type} {n r : ℕ} [CommRing S] [NormedField K]
    (a : Tensors (Formula ℤ σ) n r) (ev : MvPolynomial σ ℤ →+* S)
    (f : S →+* K) (ball : ∀ z, ‖f z‖ ≤ 1) (π : S) (s : ℕ)
    (hp : f π ≠ 0) (hlt : ‖f π‖ < 1)
    (x : Fin n → S) (P : Fin n → Fin n → S) (Q : Fin n → Fin r → S)
    (u : Fin 3 → S) (h : a.equations ev (π^s) (fun z => π^(12*s) ∣ z) x P Q u) :
    let q := f (π^s)
    a.equations (f.comp ev) 1 (fun z => ‖z‖ ≤ ‖q‖^10 ∧ ‖z‖ ≤ ‖q‖^4)
      (fun i => f (x i) / q) (fun i j => f (P i j) / q)
      (fun i j => f (Q i j) / q) (fun i => f (u i) / q) := by
  let q := f (π^s)
  have hq : q ≠ 0 := by rw [show q = (f π)^s from map_pow _ _ _]; exact pow_ne_zero s hp
  let p := fun z : K => ‖z / q^2‖ ≤ ‖q‖^10 ∧ ‖z / q^2‖ ≤ ‖q‖^4
  have he (z : S) (hz : π^(12*s) ∣ z) : p (f z) := by
    apply Q473Plus.Lie.Triple.scale_error hp (map_pow f π s) hlt
    obtain ⟨w,rfl⟩ := hz
    rw [map_mul,map_pow,norm_mul,norm_pow]
    exact mul_le_of_le_one_right (by positivity) (ball w)
  have m := a.equations_map ev (π^s) _ x P Q u f p he h
  have d := a.equations_div _ q p _ _ _ _ hq m
  have cancel (z : K) : p (q^2*z) ↔ ‖z‖ ≤ ‖q‖^10 ∧ ‖z‖ ≤ ‖q‖^4 := by
    unfold p
    rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hq)]
  have eq : (fun z => p (q^2*z)) = (fun z => ‖z‖ ≤ ‖q‖^10 ∧ ‖z‖ ≤ ‖q‖^4) :=
    funext fun z => propext (cancel z)
  rw [eq] at d
  exact d

end Q473Plus.Lie.Grid.Tensors
