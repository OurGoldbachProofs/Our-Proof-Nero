import Q473Plus.Lie.MonicChart
namespace Q473Plus.Lie.Greenberg
open Polynomial

variable {A : Type} [CommRing A] [DecidableEq A] [DecidableEq A[X]]
    {B R : Type*} [CommRing B] [Algebra A B] [CommRing R]

theorem clear_remainders (U : Submonoid A) [IsLocalization U B]
    (hu : ∀ a ∈ U, ∃ n : ℕ, 0 < n ∧ a = n)
    (F : Finset A) (h : A →+* R)
    (ker : ∀ a, h a = 0 → algebraMap A B a ∈ rational (algebraMap A B) F)
    (M : A[X]) (hm : M.Monic) {ι : Type} [Fintype ι]
    (g : ι → A[X]) (hg : ∀ i, M.map h ∣ (g i).map h) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, ∃ u : Expression A[X],
      u.value (liftedList F M) = (C (d : A))^2 * g i := by
  classical
  let r := fun i => g i %ₘ M
  have zero (i : ι) : (r i).map h = 0 := by
    rw [show r i = g i %ₘ M from rfl,map_modByMonic h hm,
      modByMonic_eq_zero_iff_dvd (hm.map h)]
    exact hg i
  let J := (i : ι) × ↥(r i).support
  have clear (j : J) : ∃ n : ℕ, 0 < n ∧
      (n : A) * (r j.1).coeff j.2 ∈ Ideal.span (F : Set A) := by
    have hz := congrArg (fun p : R[X] => p.coeff j.2) (zero j.1)
    have ha := ker ((r j.1).coeff j.2) (by simpa [coeff_map] using hz)
    rw [rational,← Ideal.map_span,IsLocalization.algebraMap_mem_map_algebraMap_iff U B] at ha
    obtain ⟨a,ha,hx⟩ := ha
    obtain ⟨n,hn,rfl⟩ := hu a ha
    exact ⟨n,hn,hx⟩
  choose n hn hc using clear
  let d := ∏ j, n j
  refine ⟨d,Finset.prod_pos (fun j _ => hn j),fun i => Expression.express _ ?_⟩
  let I := Ideal.span (liftedList F M : Set A[X])
  have low : C (d : A) * r i ∈ I := by
    have le : (Ideal.span (F : Set A)).map (C : A →+* A[X]) ≤ I := by
      rw [Ideal.map_span]
      apply Ideal.span_mono
      rintro _ ⟨x,hx,rfl⟩
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem C hx)
    apply le
    rw [Ideal.mem_map_C_iff]
    intro k
    rw [coeff_C_mul]
    by_cases hk : k ∈ (r i).support
    · let j : J := ⟨i,k,hk⟩
      obtain ⟨w,hw⟩ := (show n j ∣ d from Finset.dvd_prod_of_mem n (Finset.mem_univ j))
      rw [hw,Nat.cast_mul,mul_comm (n j : A),mul_assoc]
      exact Ideal.mul_mem_left _ _ (hc j)
    · rw [notMem_support_iff.mp hk,mul_zero]
      exact Submodule.zero_mem _
  have high : M * (g i /ₘ M) ∈ I :=
    I.mul_mem_right _ (Ideal.subset_span (Finset.mem_insert_self _ _))
  have both := I.add_mem low (I.mul_mem_left (C (d : A)) high)
  change C (d : A) * (g i %ₘ M) + _ ∈ I at both
  rw [← mul_add,modByMonic_add_div] at both
  rw [sq,mul_assoc]
  exact I.mul_mem_left _ both

end Q473Plus.Lie.Greenberg

