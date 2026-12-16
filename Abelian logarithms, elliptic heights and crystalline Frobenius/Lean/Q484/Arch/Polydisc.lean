import Q484.Arch.UnitCircle

namespace Q484.Arch

private theorem extract_axis {ι : Type*} (s : Finset ι) (e : ι → ℕ)
    (c : ι → ℂ) (k : ℕ) {B : ℝ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ j ∈ s, c j * z ^ e j‖ ≤ B) :
    ‖∑ j ∈ s with e j = k, c j‖ ≤ B := by
  let N := s.sup e + k + 1
  apply unitCircle_coeff_le (fun n => ∑ j ∈ s with e j = n, c j)
    (N := N) (k := k) (by unfold N; omega)
  intro z hz
  simp only [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  have hid (j : ι) (hj : j ∈ s) :
      (∑ n ∈ Finset.range N, if e j = n then c j * z ^ n else 0) = c j * z ^ e j := by
    have he := Finset.le_sup (f := e) hj
    have hn : e j ∈ Finset.range N := Finset.mem_range.mpr (by unfold N; omega)
    simp [hn]
  rw [Finset.sum_congr rfl hid]
  exact h z hz

private theorem extract_axes {ι σ : Type*} [DecidableEq σ]
    (t : Finset σ) (s : Finset ι) (e : ι → σ → ℕ) (c : ι → ℂ)
    (k : σ → ℕ) {B : ℝ}
    (h : ∀ z : σ → ℂ, (∀ i, ‖z i‖ = 1) →
      ‖∑ j ∈ s, c j * ∏ i ∈ t, z i ^ e j i‖ ≤ B) :
    ‖∑ j ∈ s with ∀ i ∈ t, e j i = k i, c j‖ ≤ B := by
  classical
  induction t using Finset.induction_on generalizing s with
  | empty => simpa using h (fun _ => 1) (by simp)
  | @insert i t hi ih =>
    have he : (s.filter fun j => ∀ a ∈ insert i t, e j a = k a) =
        (s.filter fun j => e j i = k i).filter (fun j => ∀ a ∈ t, e j a = k a) := by
      ext j
      simp [and_assoc]
    rw [he]
    apply ih
    intro z hz
    apply extract_axis s (fun j => e j i)
      (fun j => c j * ∏ a ∈ t, z a ^ e j a) (k i)
    intro w hw
    have hu : ∀ a, ‖Function.update z i w a‖ = 1 := by
      intro a
      by_cases ha : a = i
      · simp [ha, hw]
      · simp [ha, hz]
    refine le_trans (le_of_eq (congrArg norm ?_)) (h _ hu)
    apply Finset.sum_congr rfl
    intro j _
    have hp : (∏ a ∈ t, Function.update z i w a ^ e j a) =
        ∏ a ∈ t, z a ^ e j a := by
      apply Finset.prod_congr rfl
      intro a ha
      rw [Function.update_of_ne (show a ≠ i by intro eq; exact hi (eq ▸ ha))]
    rw [Finset.prod_insert hi, hp, Function.update_self]
    ring

theorem polycircle_sum_coeff_le {σ : Type*} [Fintype σ]
    (s : Finset (σ → ℕ)) (c : (σ → ℕ) → ℂ) (k : σ → ℕ)
    (hk : k ∈ s) {B : ℝ} (h : ∀ z : σ → ℂ, (∀ i, ‖z i‖ = 1) →
      ‖∑ j ∈ s, c j * ∏ i, z i ^ j i‖ ≤ B) :
    ‖c k‖ ≤ B := by
  classical
  have hp := extract_axes Finset.univ s id c k h
  rw [Finset.sum_eq_single k] at hp
  · exact hp
  · intro j hj hne
    simp only [Finset.mem_filter, Finset.mem_univ, forall_const, id_eq] at hj
    exact (hne (funext hj.2)).elim
  · intro hn
    exfalso
    apply hn
    simp [hk]

theorem polydisc_coeff_le {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℂ)
    (k : σ →₀ ℕ) {B : ℝ} (h : ∀ z : σ → ℂ, (∀ i, ‖z i‖ = 1) →
      ‖MvPolynomial.eval z p‖ ≤ B) :
    ‖p.coeff k‖ ≤ B := by
  classical
  have hp := extract_axes Finset.univ (insert k p.support)
    (fun j : σ →₀ ℕ => fun i => j i) (fun j => p.coeff j) k (B := B)
  rw [Finset.sum_eq_single k] at hp
  case h₀ =>
    intro j hj hne
    simp only [Finset.mem_filter, Finset.mem_univ, forall_const] at hj
    exact (hne (Finsupp.ext hj.2)).elim
  case h₁ =>
    intro hn
    exfalso
    apply hn
    simp
  apply hp
  intro z hz
  refine le_trans (le_of_eq (congrArg norm ?_)) (h z hz)
  rw [MvPolynomial.eval_eq]
  have ht (j : σ →₀ ℕ) :
      (∏ i, z i ^ j i) = ∏ i ∈ j.support, z i ^ j i := by
    exact (Finset.prod_subset (Finset.subset_univ j.support)
      (fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])).symm
  simp_rw [ht]
  by_cases hk : k ∈ p.support
  · rw [Finset.insert_eq_of_mem hk]
  · rw [Finset.sum_insert hk, MvPolynomial.notMem_support_iff.mp hk, zero_mul, zero_add]

end Q484.Arch
