import Q484.Spectral.SweepDyadic

namespace Q484.Spectral
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ}

def masks (n : ℕ) (l : ℝ) :=
  (univ : Finset (Fin n)).powerset.filter fun A => (A.card : ℝ) ≤ l * n

def sweepTerm (E Z G : Fin n → ℝ) (A B : Finset (Fin n)) :=
  (∏ j ∈ A, E j) * ((∏ j ∈ B, G j) * ∏ j ∈ Aᶜ \ B, Z j)

def sweepKept (l u : ℝ) (E Z G : Fin n → ℝ) :=
  ∑ A ∈ masks n l, ∑ B ∈ (Aᶜ).powerset.filter (fun B => (B.card : ℝ) ≤ u * n),
    sweepTerm E Z G A B

def sweepETail (l : ℝ) (E Z G : Fin n → ℝ) :=
  ∑ A ∈ (univ : Finset (Fin n)).powerset.filter (fun A => ¬ (A.card : ℝ) ≤ l * n),
    (∏ j ∈ A, E j) * ∏ j ∈ Aᶜ, (Z j + G j)

def sweepGTail (l u : ℝ) (E Z G : Fin n → ℝ) :=
  ∑ A ∈ masks n l, ∑ B ∈ (Aᶜ).powerset.filter (fun B => ¬ (B.card : ℝ) ≤ u * n),
    sweepTerm E Z G A B

private theorem full_diff (A : Finset (Fin n)) : univ \ A = Aᶜ := by
  ext j
  simp

theorem sweep_split (l u : ℝ) (E Z G : Fin n → ℝ) :
    (∏ j, (E j + (Z j + G j))) =
      sweepKept l u E Z G + sweepGTail l u E Z G + sweepETail l E Z G := by
  rw [prod_add, ← sum_filter_add_sum_filter_not _ (fun A => (A.card : ℝ) ≤ l * n)]
  unfold sweepKept sweepGTail sweepETail masks
  simp only [full_diff, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun A _ => ?_
  rw [sum_filter_add_sum_filter_not]
  simp only [add_comm (Z _) (G _), prod_add, mul_sum, sweepTerm]

private theorem mask_prod (A T : Finset (Fin n)) (h : A ⊆ T) (X Y : Fin n → ℝ) :
    (∏ j ∈ T, if j ∈ A then X j else Y j) =
      (∏ j ∈ A, X j) * ∏ j ∈ T \ A, Y j := by
  have hu : A ∪ (T \ A) = T := by
    ext j
    simp only [mem_union, mem_sdiff]
    exact ⟨fun w => w.elim (fun a => h a) And.left, fun w => or_iff_not_imp_left.mpr fun a => ⟨w, a⟩⟩
  have hd : Disjoint A (T \ A) := disjoint_left.mpr fun _ ha ht => (mem_sdiff.mp ht).2 ha
  conv_lhs => rw [← hu, prod_union hd]
  congr 1
  · exact prod_congr rfl fun j hj => ite_eq_left hj
  · exact prod_congr rfl fun j hj => ite_eq_right (mem_sdiff.mp hj).2

private theorem scaled_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ) (r : ℝ)
    (h : ∀ i ∈ s, ∃ a : ℤ, x i = r * (a : ℝ)) :
    ∃ a : ℤ, (∑ i ∈ s, x i) = r * (a : ℝ) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a, ha⟩ := h i (mem_insert_self _ _)
    obtain ⟨b, hb⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    exact ⟨a + b, by rw [sum_insert hi, ha, hb, Int.cast_add, mul_add]⟩

theorem sweep_expansion {ι : Type*} (s : Finset ι) (c : ι → ℤ) (E Z G : ι → Fin n → ℝ)
    (l u : ℝ) (b q : ℕ) (hu : 0 ≤ u * q - (1 - u) * b)
    (he : ∀ i ∈ s, ∀ j, ∃ a : ℤ, E i j = (a : ℝ) / 2 ^ b)
    (hz : ∀ i ∈ s, ∀ j, ∃ a : ℤ, Z i j = (a : ℝ) / 2 ^ b)
    (hg : ∀ i ∈ s, ∀ j, ∃ a : ℤ, G i j = 2 ^ q * (a : ℝ)) :
    let kept := ∑ i ∈ s, (c i : ℝ) * sweepKept l u (E i) (Z i) (G i)
    let large := ∑ i ∈ s, (c i : ℝ) * sweepGTail l u (E i) (Z i) (G i)
    let err := ∑ i ∈ s, (c i : ℝ) * sweepETail l (E i) (Z i) (G i)
    (∑ i ∈ s, (c i : ℝ) * ∏ j, (E i j + (Z i j + G i j))) = kept + large + err ∧
    (∃ a : ℤ, large = 2 ^ ⌈(u * q - (1 - u) * b) * n⌉₊ * (a : ℝ)) ∧
    (∃ a : ℤ, err = (a : ℝ) / 2 ^ (b * n)) := by
  dsimp only
  refine ⟨by simp only [sweep_split l u, mul_add, sum_add_distrib], ?_, ?_⟩
  · apply discard_sum
    intro i hi
    unfold sweepGTail
    rw [mul_sum]
    apply discard_sum
    intro A _
    rw [mul_sum]
    let F := fun j => if j ∈ A then E i j else Z i j
    have hf : ∀ j, ∃ a : ℤ, F j = (a : ℝ) / 2 ^ b := by
      intro j
      unfold F
      split
      · exact he i hi j
      · exact hz i hi j
    let t := (Aᶜ).powerset.filter (fun B => ¬ (B.card : ℝ) ≤ u * n)
    obtain ⟨a, ha⟩ := sweep_large_divisibility t n q b u id (fun _ => G i)
      (fun _ => F) (fun _ => c i) (fun _ _ => hg i hi) (fun _ _ => hf) hu
      (fun _ h => lt_of_not_ge (mem_filter.mp h).2)
    refine ⟨a, Eq.trans ?_ ha⟩
    refine sum_congr rfl fun B hB => ?_
    have hb := mem_powerset.mp (mem_filter.mp hB).1
    have hab : A ⊆ Bᶜ := fun j hj => mem_compl.mpr fun h => mem_compl.mp (hb h) hj
    have heq : Bᶜ \ A = Aᶜ \ B := by ext j; simp [and_comm]
    simp only [id, F, sweepTerm, mask_prod A Bᶜ hab, heq]
    ring
  · simp only [div_eq_inv_mul]
    apply scaled_sum
    intro i hi
    unfold sweepETail
    rw [mul_sum]
    let F := fun (A : Finset (Fin n)) j => if j ∈ A then E i j else Z i j + G i j
    have hf : ∀ A j, ∃ a : ℤ, F A j = (a : ℝ) / 2 ^ b := by
      intro A j
      unfold F
      split
      · exact he i hi j
      · obtain ⟨z, hz'⟩ := hz i hi j
        obtain ⟨g, hg'⟩ := hg i hi j
        refine ⟨z + 2 ^ q * g * 2 ^ b, ?_⟩
        rw [hz', hg']
        push_cast
        field_simp
    let t := (univ : Finset (Fin n)).powerset.filter (fun A => ¬ (A.card : ℝ) ≤ l * n)
    obtain ⟨a, ha⟩ := sweep_error_denominator t n b F (fun _ => c i) (fun A _ => hf A)
    refine ⟨a, ?_⟩
    rw [← div_eq_inv_mul, ← ha]
    refine sum_congr rfl fun A _ => ?_
    rw [show (∏ j, F A j) = _ from mask_prod A univ (subset_univ _) (E i)
      (fun j => Z i j + G i j), full_diff]

end
end Q484.Spectral
