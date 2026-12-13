import GapsSieveCRTFibres
import GapsSieveBase
open Finset
namespace Gaps.Sieve

theorem crt_box {K W N : ℕ} {s t : ℝ} {f : (Fin K→ℕ)→ℝ}
    {z : (Fin K→ℕ) × (Fin K→ℕ)} (hn : 1 ≤ N) (le : s+s ≤ t)
    (hf : ∀ d ∈ box K W N, f d ≠ 0 → ((∏ i,d i : ℕ):ℝ) ≤ (N:ℝ)^s)
    (hd : z.1 ∈ box K W N) (he : z.2 ∈ box K W N) (fd : f z.1 ≠ 0) (fe : f z.2 ≠ 0) :
    tupleFree z ∧ (∀ i, (z.1 i).Coprime W ∧ (z.2 i).Coprime W) ∧
      (modulus z:ℝ) ≤ (N:ℝ)^t := by
  have d := fun i => (mem_filter.mp (Fintype.mem_piFinset.mp hd i)).2
  have e := fun i => (mem_filter.mp (Fintype.mem_piFinset.mp he i)).2
  refine ⟨fun i => ⟨(d i).1,(e i).1⟩,fun i => ⟨(d i).2,(e i).2⟩,?_⟩
  have pos : 0 < ∏ i, z.1 i * z.2 i :=
    prod_pos fun i _ => Nat.mul_pos (Nat.pos_of_ne_zero (d i).1.ne_zero)
      (Nat.pos_of_ne_zero (e i).1.ne_zero)
  have mul := Nat.le_of_dvd pos (modulus_dvd z)
  rw [prod_mul_distrib] at mul
  have h : (1:ℝ) ≤ N := by exact_mod_cast hn
  calc
    _ ≤ ((∏ i,z.1 i : ℕ):ℝ) * ((∏ i,z.2 i : ℕ):ℝ) := by exact_mod_cast mul
    _ ≤ (N:ℝ)^s * (N:ℝ)^s := mul_le_mul (hf _ hd fd) (hf _ he fe) (by positivity) (by positivity)
    _ ≤ _ := by rw [← Real.rpow_add (by linarith : (0:ℝ)<N)]; exact Real.rpow_le_rpow_of_exponent_le h le
#print axioms crt_box
end Gaps.Sieve
