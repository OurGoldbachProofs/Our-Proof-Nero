import Q484.Signed.SigmaDivisor
import Q484.Signed.SigmaPole
import Q484.Signed.SigmaClass

namespace Q484.Signed
open PowerSeries

variable {K A M : Type*} [Field K] [AddCommGroup A] [DecidableEq A] [CommGroup M]
    (G : AddSubgroup A) [Fintype G] [DecidablePred (· ∈ G)]
    (ord : A → M →* Multiplicative ℤ) (l : M) (x : G → M)
    (hl : ∀ P, ord P l = 1)
    (hx : ∀ P, ∀ T : G, T ≠ 0 → (ord P (x T)).toAdd =
      (if P = (T : A) then (1 : ℤ) else 0) +
      (if P = -(T : A) then 1 else 0) - 2 * (if P = 0 then 1 else 0))
    (F : A → PowerSeries K)
    (hlocal : ∀ P, ∃ (a b : ℕ) (u L xf xi vf vi : PowerSeries K),
      constantCoeff u ≠ 0 ∧
      (ord P (l ^ 2 * ∏ T ∈ (Finset.univ : Finset G).erase 0, x T)).toAdd =
        (a : ℤ) - b ∧
      L * (X ^ a * u) * X ^ b =
        X * (derivative (X ^ a * u) * X ^ b - (X ^ a * u) * derivative (X ^ b)) ∧
      xf = C (if P ∈ G then 1 else 0) + X ^ 2 * vf ∧
      xi = C (if P = 0 then 1 else 0) + X ^ 2 * vi ∧
      F P = -2 * xf + 2 * C (Fintype.card G : K) * xi - (X * derivative L - L))

include hl hx hlocal

/-- §8, lines 3805–3818. F P is the expansion multiplied by X². -/
theorem sigma_regular : ∀ P, X ^ 2 ∣ F P := by
  intro P
  obtain ⟨a,b,u,L,xf,xi,vf,vi,hu,ho,hL,hf,hi,hF⟩ := hlocal P
  rw [sigma_product_order G P (ord P) l x (hl P) (hx P)] at ho
  obtain ⟨L',hL',hd⟩ := sigma_pole_expansion a b u hu
  have hu0 : u ≠ 0 := fun h => hu (by rw [h, map_zero])
  have he : L = L' := mul_right_cancel₀
    (mul_ne_zero (pow_ne_zero a PowerSeries.X_ne_zero) hu0)
    (mul_right_cancel₀ (pow_ne_zero b PowerSeries.X_ne_zero) (hL.trans hL'.symm))
  rw [hF, he, hd]
  have hm : a + 2 * Fintype.card G * (if P = 0 then 1 else 0) =
      b + 2 * (if P ∈ G then 1 else 0) := by
    by_cases h : P = 0 <;> by_cases k : P ∈ G <;> simp [h, k] at ho ⊢ <;> omega
  exact ⟨_, sigma_poles_cancel a b _ _ _ hm xf xi vf vi
    (derivative (derivative u * u⁻¹)) (by simpa using hf) (by simpa using hi)⟩

/-- External input: regular functions on a geometrically integral
projective curve over an algebraically closed field are constant.
Here expand f P is X² times the local expansion for functions
whose poles have order at most two. -/
theorem sigma_regular_constant {V : Type*} (expand : V → A → PowerSeries K)
    (cst : K → V) (regular_constant : ∀ f : V, (∀ P, X ^ 2 ∣ expand f P) →
      ∃ c, f = cst c) (f : V) (hf : expand f = F) : ∃ c, f = cst c := by
  apply regular_constant
  rw [hf]
  exact sigma_regular G ord l x hl hx F hlocal

theorem sigma_regular_origin {V H : Type*} [AddCommGroup H] [Module K H]
    (expand : V → A → PowerSeries K) (cst : K → V)
    (regular_constant : ∀ f : V, (∀ P, X ^ 2 ∣ expand f P) → ∃ c, f = cst c)
    (f : V) (hf : expand f = F) (hc : ∀ c, expand (cst c) 0 = X ^ 2 * C c)
    (cl : V → H) {ω η xf : H} {l' v μ : K}
    (hω : ω ≠ 0) (hp : l' • xf = v • η + μ • ω) (hn : l' * v = Fintype.card G)
    (hcl : ∀ c, cl (cst c) = c • ω)
    (hclass : cl f = (-2 * l' ^ 2) • xf + (2 * (Fintype.card G : K)) • η) :
    F 0 = X ^ 2 * C (-2 * l' * μ) := by
  obtain ⟨c, he⟩ := sigma_regular_constant G ord l x hl hx F hlocal
    expand cst regular_constant f hf
  rw [he, hcl] at hclass
  rw [← hf, he, hc, sigma_class_constant hω hp hn hclass]

end Q484.Signed
