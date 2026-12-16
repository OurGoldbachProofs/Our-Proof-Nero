import Mathlib

namespace Q484.Stopping

open MvPolynomial

/-- A separating family of linear forms on a finite-dimensional space has
a finite separating subfamily. Minimize the dimension of the common kernel. -/
theorem finite_separating_forms {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f : ι → V →ₗ[K] K)
    (h : ∀ v, (∀ i, f i v = 0) → v = 0) :
    ∃ s : Finset ι, ∀ v, (∀ i ∈ s, f i v = 0) → v = 0 := by
  classical
  let N (s : Finset ι) : Submodule K V :=
    { carrier := {v | ∀ i ∈ s, f i v = 0}
      zero_mem' := by intro i _; exact map_zero _
      add_mem' := by
        intro a b ha hb i hi
        rw [map_add, ha i hi, hb i hi, add_zero]
      smul_mem' := by
        intro c a ha i hi
        rw [map_smul, ha i hi, smul_zero] }
  have hex : ∃ n : ℕ, ∃ s : Finset ι, Module.finrank K (N s) = n :=
    ⟨_, ∅, rfl⟩
  obtain ⟨s, hs⟩ := Nat.find_spec hex
  refine ⟨s, fun v hv => h v fun i => ?_⟩
  by_contra hi
  have hlt : N (insert i s) < N s := by
    refine lt_of_le_not_ge ?_ ?_
    · intro a ha j hj
      exact ha j (Finset.mem_insert_of_mem hj)
    · intro hle
      have hv' : v ∈ N (insert i s) := hle hv
      exact hi (hv' i (Finset.mem_insert_self _ _))
  have hd := Submodule.finrank_lt_finrank_of_lt hlt
  rw [hs] at hd
  exact (Nat.find_min hex hd) ⟨insert i s, rfl⟩

/-- L1238–1241. The polynomial D can be the determinant of the
parameterized matrix. The finite set works for all polynomials at once. -/
theorem finite_integral_tests {σ K : Type*} [Finite σ] [Field K] [CharZero K]
    (D : MvPolynomial σ K) (hD : D ≠ 0) (d : ℕ) :
    ∃ s : Finset (σ → ℤ),
      (∀ b ∈ s, eval (fun i => (b i : K)) D ≠ 0) ∧
      ∀ p : MvPolynomial σ K, p.totalDegree ≤ d →
        (∀ b ∈ s, eval (fun i => (b i : K)) p = 0) → p = 0 := by
  classical
  let B := {b : σ → ℤ // eval (fun i => (b i : K)) D ≠ 0}
  let V := restrictTotalDegree σ K d
  let f : B → V →ₗ[K] K := fun b =>
    (aeval (fun i => (b.val i : K)) : MvPolynomial σ K →ₐ[K] K).toLinearMap.comp V.subtype
  have hf (b : B) (p : V) : f b p = eval (fun i => (b.val i : K)) p.val := by
    rfl
  have sep : ∀ p, (∀ b, f b p = 0) → p = 0 := by
    intro p hp
    have hz : D * p.val = 0 := by
      apply MvPolynomial.funext_set (fun _ => Set.range (fun n : ℤ => (n : K)))
        (fun _ => by
          rw [← Set.image_univ]
          exact Set.infinite_univ.image (Int.cast_injective (α := K)).injOn)
      intro x hx
      choose b hb using fun i => hx i (Set.mem_univ i)
      have he : (fun i => (b i : K)) = x := _root_.funext hb
      rw [← he, map_mul, map_zero]
      by_cases h : eval (fun i => (b i : K)) D = 0
      · rw [h, zero_mul]
      · have hp' := hp ⟨b, h⟩
        rw [hf] at hp'
        exact mul_eq_zero_of_right _ hp'
    exact Subtype.ext ((mul_eq_zero.mp hz).resolve_left hD)
  obtain ⟨t, ht⟩ := finite_separating_forms f sep
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · intro b hb
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hb
    exact c.property
  · intro p hdeg hp
    let q : V := ⟨p, (mem_restrictTotalDegree _ _ _).mpr hdeg⟩
    have hq : q = 0 := by
      apply ht
      intro b hb
      rw [hf]
      exact hp b.val (Finset.mem_image_of_mem _ hb)
    exact congrArg Subtype.val hq

open Filter

/-- L1242. A single nonsingular integral parameter detects failures
frequently, even if the polynomial witnessing failure varies. -/
theorem frequently_fixed_integral_test {σ K α : Type*} [Finite σ] [Field K]
    [CharZero K] (D : MvPolynomial σ K) (hD : D ≠ 0) (d : ℕ)
    (l : Filter α) (p : α → MvPolynomial σ K)
    (hp : ∃ᶠ n in l, (p n).totalDegree ≤ d ∧ p n ≠ 0) :
    ∃ b : σ → ℤ, eval (fun i => (b i : K)) D ≠ 0 ∧
      ∃ᶠ n in l, eval (fun i => (b i : K)) (p n) ≠ 0 := by
  classical
  obtain ⟨s, hs, htest⟩ := finite_integral_tests D hD d
  have h : ∃ᶠ n in l, ∃ b : ↥s, eval (fun i => (b.val i : K)) (p n) ≠ 0 := by
    apply hp.mono
    rintro n ⟨hd, hn⟩
    by_contra hnone
    apply hn
    apply htest _ hd
    intro b hb
    by_contra hne
    exact hnone ⟨⟨b, hb⟩, hne⟩
  obtain ⟨b, hb⟩ := Filter.frequently_exists.mp h
  exact ⟨b.val, hs _ b.property, hb⟩

end Q484.Stopping
