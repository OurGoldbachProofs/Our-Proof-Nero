import GapsSieveTenLocal
import GapsSieveCRTBase
open Finset
open scoped Classical
namespace Gaps.Sieve
noncomputable section
variable {K p : ℕ}
private def inverseRes (p a : ℕ) := if a % p = 0 then 0 else p - a % p
private theorem inv_lt (hp : 2 < p) (a : ℕ) : inverseRes p a < p := by
  unfold inverseRes
  split <;> omega
private theorem inv_inj (hp : 2 < p) {a b : ℕ} (h : inverseRes p a = inverseRes p b) :
    a%p = b%p := by
  have := Nat.mod_lt a (show 0 < p by omega)
  have := Nat.mod_lt b (show 0 < p by omega)
  unfold inverseRes at h
  split_ifs at h <;> omega
private theorem inv_dvd {x : ℕ} (hx : x < p) (a : ℕ) : p ∣ x+a ↔ inverseRes p a = x := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mod_eq_of_lt hx]
  have hm := Nat.mod_lt a (show 0 < p by omega)
  unfold inverseRes
  by_cases h : x + a % p < p
  · rw [Nat.mod_eq_of_lt h]; split <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega : p ≤ x + a % p), Nat.mod_eq_of_lt (by omega : x + a % p - p < p)]
    split <;> omega
private def allowed (p : ℕ) (b : Option ℕ) :=
  (range p).filter fun x => ∀ a ∈ b, ¬ p ∣ x+a

private theorem allowed_card (hp : 2 < p) (b : Option ℕ) :
    (allowed p b).card = if b.isSome then p-1 else p := by
  cases b with
  | none => simp [allowed]
  | some a =>
    have e : allowed p (some a) = (range p).erase (inverseRes p a) := by
      ext x
      by_cases hx : x < p
      · simp [allowed,hx,inv_dvd hx,ne_comm]
      · simp [allowed,hx]
    rw [e,card_erase_of_mem (mem_range.mpr (inv_lt hp a))]
    simp

private theorem crt_sum_local (H : Fin K → ℕ) (b : Option ℕ) (hp : 2 < p) (S T : Finset (Fin K)) :
    crtLocal H b p S T =
      localSum p (fun i => inverseRes p (H i)) (allowed p b) S T / (allowed p b).card := by
  unfold crtLocal localSum
  congr 1
  · unfold allowed
    rw [sum_filter]
    apply sum_congr rfl
    intro x hx
    simp only [crtEntry,localValue,inv_dvd (mem_range.mp hx)]
  · rw [allowed_card hp b]
    split <;> simp [Nat.cast_sub (by omega : 1 ≤ p)]

theorem crtLocal_bound {H : Fin K → ℕ} {primeShift : Option ℕ} (hp : 2 < p)
    (hi : Function.Injective (fun i => H i % p)) (hu : ∀ a ∈ primeShift, ∀ i, H i % p ≠ a % p)
    (S T : Finset (Fin K)) :
    |crtLocal H primeShift p S T - if S=T then (((p:ℝ)-1)⁻¹)^S.card else 0| ≤ 32 / (p:ℝ)^2 := by
  rw [crt_sum_local H primeShift hp]
  refine localSum_bound hp (fun _ _ e => hi (inv_inj hp e)) ?_ ?_ ?_ S T
  · intro i
    refine mem_filter.mpr ⟨mem_range.mpr (inv_lt hp _),?_⟩
    intro a ha e
    exact hu a ha i (inv_inj hp ((inv_dvd (inv_lt hp _) a).mp e).symm)
  · rw [allowed_card hp]; split <;> omega
  · rw [allowed_card hp]; split <;> omega

theorem crtLocal_empty (H : Fin K → ℕ) (primeShift : Option ℕ) (hp : 2 < p) :
    crtLocal H primeShift p ∅ ∅ = 1 := by
  rw [crt_sum_local H primeShift hp]
  have hn : (allowed p primeShift).card ≠ 0 := by rw [allowed_card hp]; split <;> omega
  simp [localSum,hn]
#print axioms crtLocal_bound
#print axioms crtLocal_empty
end
end Gaps.Sieve
