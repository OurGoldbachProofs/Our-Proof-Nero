import GapsSieveCRTBase
open Finset
namespace Gaps.Sieve
variable {K : ℕ} {i j : Fin K} {α : Type*}

theorem prod_pair_split [CommMonoid α] (hij : i ≠ j) (f : Fin K → ℕ → α)
    (d : Fin K → ℕ) :
    (∏ k, f k (d k)) = f i (d i) * f j (d j) * ∏ k ∈ (univ.erase i).erase j, f k (d k) := by
  rw [← mul_prod_erase _ (fun k => f k (d k)) (mem_univ i),
    ← mul_prod_erase _ _ (show j ∈ univ.erase i from mem_erase.mpr ⟨hij.symm,mem_univ j⟩),
    mul_assoc]

theorem prod_pair_swap [CommMonoid α] (hij : i ≠ j) (f : Fin K → ℕ → α)
    (d : Fin K → ℕ) (u v : ℕ) :
    (∏ k, f k ((Function.update (Function.update d i u) j v) k)) =
    f i u * f j v * ∏ k ∈ (univ.erase i).erase j, f k (d k) := by
  rw [prod_pair_split hij f, Function.update_of_ne hij, Function.update_self, Function.update_self]
  congr 1
  apply prod_congr rfl
  intro k hk
  rw [Function.update_of_ne (mem_erase.mp hk).1,
    Function.update_of_ne (mem_erase.mp (mem_erase.mp hk).2).1]

theorem sum_pair_swap [AddCommMonoid α] (hij : i ≠ j) (s : Finset ℕ)
    (F : (Fin K → ℕ) → ℕ → ℕ → α) :
    (∑ d ∈ Fintype.piFinset (fun _ : Fin K => s), ∑ u ∈ s, ∑ v ∈ s, F d u v) =
    ∑ d ∈ Fintype.piFinset (fun _ : Fin K => s), ∑ u ∈ s, ∑ v ∈ s,
      F (Function.update (Function.update d i u) j v) (d i) (d j) := by
  let S := Fintype.piFinset (fun _ : Fin K => s) ×ˢ (s ×ˢ s)
  let T : (Fin K → ℕ) × ℕ × ℕ → (Fin K → ℕ) × ℕ × ℕ :=
    fun z => (Function.update (Function.update z.1 i z.2.1) j z.2.2,z.1 i,z.1 j)
  have inv : Function.Involutive T := by
    rintro ⟨d,u,v⟩
    apply Prod.ext
    · funext k
      by_cases hi : k = i
      · subst k; simp [T,hij]
      by_cases hj : k = j
      · subst k; simp [T,hij.symm]
      simp [T,hi,hj]
    · simp [T,hij]
  have closed : ∀ z ∈ S, T z ∈ S := by
    rintro ⟨d,u,v⟩ hz
    obtain ⟨hd,h⟩ := mem_product.mp hz
    obtain ⟨hu,hv⟩ := mem_product.mp h
    have hd' := Fintype.mem_piFinset.mp hd
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr ?_,mem_product.mpr ⟨hd' i,hd' j⟩⟩
    intro k
    by_cases hj : k = j
    · subst k; simpa [T] using hv
    by_cases hi : k = i
    · subst k; simpa [T,hij] using hu
    simpa [T,hj,hi] using hd' k
  have e : (∑ z ∈ S, F (T z).1 (T z).2.1 (T z).2.2) = ∑ z ∈ S, F z.1 z.2.1 z.2.2 :=
    sum_bij' (fun z _ => T z) (fun z _ => T z) closed closed
      (fun z _ => inv z) (fun z _ => inv z) (fun _ _ => rfl)
  simpa only [S,T,sum_product] using e.symm

theorem crtFactor_pair_swap (hij : i ≠ j) (H d : Fin K → ℕ) (n u v : ℕ) :
    crtFactor H (Function.update (Function.update d i u) j v) n *
      (∏ p ∈ (d i).primeFactors, crtEntry p (H i) n) *
      (∏ p ∈ (d j).primeFactors, crtEntry p (H j) n) =
    crtFactor H d n * (∏ p ∈ u.primeFactors, crtEntry p (H i) n) *
      (∏ p ∈ v.primeFactors, crtEntry p (H j) n) := by
  let f := fun k (a : ℕ) => ∏ p ∈ a.primeFactors, crtEntry p (H k) n
  unfold crtFactor
  rw [prod_pair_swap hij f d u v, prod_pair_split hij f d]
  unfold f
  ac_rfl
#print axioms crtFactor_pair_swap
#print axioms sum_pair_swap
end Gaps.Sieve
