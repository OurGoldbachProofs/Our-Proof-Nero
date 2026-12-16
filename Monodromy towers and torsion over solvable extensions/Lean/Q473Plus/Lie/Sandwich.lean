import Q473Plus.Lie.RepeatedBlock
namespace Q473Plus.Lie.Nearby
open Matrix
variable {R V : Type} [CommRing R] [CommRing V] {r d : ℕ}

def flat (j : R →+* V) (β : Fin r → V) (x : Fin r → Fin d → R) (i : Fin d) :=
  ∑ k, β k * j (x k i)

def act (f : Fin r → Fin r → Matrix (Fin d) (Fin d) R)
    (x : Fin r → Fin d → R) (k : Fin r) (i : Fin d) :=
  ∑ l, ∑ a, f k l i a * x l a

def columnBlock (j : R →+* V) (β : Fin r → V)
    (f : Fin r → Fin r → Matrix (Fin d) (Fin d) R) (l : Fin r) :=
  ∑ k, β k • (f k l).map j

theorem flat_act (j : R →+* V) (β : Fin r → V)
    (f : Fin r → Fin r → Matrix (Fin d) (Fin d) R)
    (x : Fin r → Fin d → R) (i : Fin d) :
    flat j β (act f x) i = ∑ l, ∑ a, columnBlock j β f l i a * j (x l a) := by
  simp only [flat, act, map_sum, map_mul, Finset.mul_sum, columnBlock,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

def along (j : R →+* V) (β : Fin r → V) (t : V) (w : Fin d → V)
    (x : Fin r → Fin d → R) : Prop :=
  ∃ c : V, ∀ i, t ∣ flat j β x i - w i * c

theorem along_columns (j : R →+* V) (β : Fin r → V) (t : V) (w : Fin d → V)
    (f : Fin r → Fin r → Matrix (Fin d) (Fin d) R)
    (h : ∀ x, along j β t w (act f x)) (l : Fin r) :
    ∃ u : Fin d → V, ∀ i a, t ∣ columnBlock j β f l i a - w i * u a := by
  have H : ∀ a, ∃ c : V, ∀ i, t ∣ columnBlock j β f l i a - w i * c := by
    intro a
    obtain ⟨c,hc⟩ := h (fun k b => if k = l then (if b = a then 1 else 0) else 0)
    refine ⟨c,fun i => ?_⟩
    simpa [flat_act,apply_ite, mul_ite] using hc i
  choose u hu using H
  exact ⟨u,fun i a => hu a i⟩

variable [IsDomain V] [ValuationRing V]
theorem along_dvd (j : R →+* V) (β : Fin r → V) (t δ : V) (w : Fin d → V)
    (f : Fin r → Fin r → Matrix (Fin d) (Fin d) R)
    (h : ∀ x, along j β t w (act f x))
    (P Q : Matrix (Fin d) (Fin d) V) (inv : Q * P = δ • (1 : Matrix (Fin d) (Fin d) V))
    (rep : ∀ l, Repeated (P * columnBlock j β f l * Q))
    (x : Fin r → Fin d → R) (i : Fin d) : t ∣ δ^2 * flat j β (act f x) i := by
  rw [flat_act,Finset.mul_sum]
  refine Finset.dvd_sum fun l _ => ?_
  obtain ⟨u,hu⟩ := along_columns j β t w f h l
  rw [Finset.mul_sum]
  refine Finset.dvd_sum fun a _ => ?_
  rw [← mul_assoc]
  exact dvd_mul_of_dvd_left (repeated_transfer t δ P Q _ inv (rep l) w u hu i a) _

theorem depth_contradiction (p δ y : V) (a b n : ℕ) (hn : a + b < n)
    (hp : p ≠ 0) (hnp : ¬ IsUnit p) (hδ : δ^2 ∣ p^a)
    (hy : p^n ∣ δ^2 * y) (hc : p^n ∣ y - p^b) : False := by
  have hh := dvd_sub hy (dvd_mul_of_dvd_right hc (δ^2))
  rw [mul_sub,sub_sub_cancel] at hh
  have ht : p^(a+b+1) ∣ p^(a+b) := by
    apply (pow_dvd_pow p hn).trans
    rw [pow_add]
    exact hh.trans (mul_dvd_mul_right hδ _)
  rw [pow_succ] at ht
  obtain ⟨z,hz⟩ := ht
  rw [mul_assoc] at hz
  exact hnp (isUnit_of_dvd_one ⟨z,mul_left_cancel₀ (pow_ne_zero (a+b) hp)
    ((mul_one _).trans hz)⟩)
end Q473Plus.Lie.Nearby
