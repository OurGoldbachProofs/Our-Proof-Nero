import Mathlib

/-! L1214. A triangular basis construction in the coordinates of the original
independent columns. Reducing each nonpivot coefficient modulo the common
denominator costs only a factor equal to the number of columns. -/

namespace Q484.Stopping

open Finset

variable {κ ι : Type*} [Fintype ι] [DecidableEq ι]
  {L : Submodule ℤ (κ → ℤ)} {D H : ℤ}
  {v : ι → L} {f : ι → L →ₗ[ℤ] ℤ}

private def supportedOnCols (f : ι → L →ₗ[ℤ] ℤ) (s : Finset ι) (x : L) :=
  ∀ j, j ∉ s → f j x = 0

omit [Fintype ι] in
private lemma reducedPivot (hD : 0 < D)
    (diag : ∀ i j, f i (v j) = if i = j then D else 0)
    (s : Finset ι) (i : ι) (hi : i ∉ s) :
    ∃ b : L, supportedOnCols f (insert i s) b ∧ 0 < f i b ∧
      (∀ j, |f j b| ≤ D) ∧
      ∀ x, supportedOnCols f (insert i s) x → f i b ∣ f i x := by
  classical
  have vi : supportedOnCols f (insert i s) (v i) := by
    intro j hj
    simp [diag, show j ≠ i from fun e => hj (by simp [e])]
  let P : ℕ → Prop := fun n => ∃ x : L, supportedOnCols f (insert i s) x ∧
    0 < f i x ∧ (f i x).toNat = n
  have ex : ∃ n, P n := ⟨_, v i, vi, by simpa [diag] using hD, rfl⟩
  obtain ⟨u, hu, pos, hn⟩ := Nat.find_spec ex
  have least : ∀ x, supportedOnCols f (insert i s) x → 0 < f i x → f i u ≤ f i x := by
    intro x hx hp
    have he := Nat.find_min' ex (show P (f i x).toNat from ⟨x, hx, hp, rfl⟩)
    omega
  have upper := least (v i) vi (by simpa [diag] using hD)
  simp only [diag] at upper
  let b : L := u - ∑ j ∈ s, (f j u / D) • v j
  have coeff (j : ι) : f j b = f j u - if j ∈ s then (f j u / D) * D else 0 := by
    simp [b, map_sum, diag, mul_ite]
  have piv : f i b = f i u := by simp [coeff, hi]
  refine ⟨b, ?_, by rwa [piv], ?_, ?_⟩
  · intro j hj
    have hjs : j ∉ s := fun h => hj (mem_insert_of_mem h)
    simp [coeff, hjs, hu j hj]
  · intro j
    by_cases h : j ∈ s
    · rw [coeff, ite_eq_left h, mul_comm, ← Int.emod_def]
      rw [abs_of_nonneg (Int.emod_nonneg _ hD.ne')]
      exact (Int.emod_lt_of_pos _ hD).le
    · by_cases e : j = i
      · subst j
        rwa [piv, abs_of_pos pos]
      · simp [coeff, h, hu j (by simp [e, h]), hD.le]
  · intro x hx
    rw [piv, Int.dvd_iff_emod_eq_zero]
    by_contra h
    let y : L := x - (f i x / f i u) • u
    have hy : supportedOnCols f (insert i s) y := by
      intro j hj
      simp [y, hx j hj, hu j hj]
    have eq : f i y = f i x % f i u := by
      simp [y, Int.emod_def, mul_comm]
    have hp := Int.emod_nonneg (f i x) pos.ne'
    have hl := Int.emod_lt_of_pos (f i x) pos
    have hle := least y hy (by omega)
    omega

omit [DecidableEq ι] in
private lemma boundFromCoords (hD : 0 < D) (_hH : 0 ≤ H)
    (hv : ∀ i k, |(v i : κ → ℤ) k| ≤ H)
    (expand : ∀ x : L, D • x = ∑ i, f i x • v i)
    (x : L) (hx : ∀ i, |f i x| ≤ D) (k : κ) :
    |(x : κ → ℤ) k| ≤ (Fintype.card ι : ℤ) * H := by
  have he := congrArg (fun y : L => (y : κ → ℤ) k) (expand x)
  simp only [Submodule.coe_smul, Submodule.coe_sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at he
  apply le_of_mul_le_mul_left _ hD
  rw [← abs_of_pos hD, ← abs_mul, he, abs_of_pos hD]
  calc
    _ ≤ ∑ i, |f i x * (v i : κ → ℤ) k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, D * H := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hx i) (hv i k) (abs_nonneg _) hD.le
    _ = _ := by simp; ring

private lemma triangularCols (hD : 0 < D) (hH : 0 ≤ H)
    (hv : ∀ i k, |(v i : κ → ℤ) k| ≤ H)
    (diag : ∀ i j, f i (v j) = if i = j then D else 0)
    (expand : ∀ x : L, D • x = ∑ i, f i x • v i)
    (s : Finset ι) :
    ∃ b : ι → L,
      (∀ i ∈ s, supportedOnCols f s (b i)) ∧
      (∀ i ∈ s, ∀ k, |(b i : κ → ℤ) k| ≤ (Fintype.card ι : ℤ) * H) ∧
      (∀ c : ι → ℤ, ∑ j ∈ s, c j • b j = 0 → ∀ i ∈ s, c i = 0) ∧
      ∀ x : L, supportedOnCols f s x → ∃ c : ι → ℤ, ∑ j ∈ s, c j • b j = x := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨v, by simp, by simp, by simp, ?_⟩
    intro x hx
    have he := expand x
    have hz (j : ι) := hx j (by simp)
    simp only [hz, zero_smul, sum_const_zero] at he
    exact ⟨0, by rw [sum_empty, (smul_eq_zero.mp he).resolve_left hD.ne']⟩
  | @insert i s hi ih =>
    obtain ⟨b, hb, hbound, hind, hspan⟩ := ih
    obtain ⟨u, hu, hp, hsmall, hdvd⟩ := reducedPivot hD diag s i hi
    let a := Function.update b i u
    have ai : a i = u := Function.update_self _ _ _
    have aj (j : ι) (hj : j ∈ s) : a j = b j :=
      Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _ _
    have tail (c : ι → ℤ) : ∑ j ∈ s, c j • a j = ∑ j ∈ s, c j • b j :=
      sum_congr rfl fun j hj => by rw [aj j hj]
    refine ⟨a, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | h
      · rwa [ai]
      · rw [aj j h]
        exact fun k hk => hb j h k fun hks => hk (mem_insert_of_mem hks)
    · intro j hj
      rcases mem_insert.mp hj with rfl | h
      · rw [ai]
        exact boundFromCoords hD hH hv expand u hsmall
      · rw [aj j h]
        exact hbound j h
    · intro c hc
      rw [sum_insert hi, ai, tail] at hc
      have hzero : f i (∑ j ∈ s, c j • b j) = 0 := by
        rw [map_sum]
        exact sum_eq_zero fun j hj => by simp [hb j hj i hi]
      have hci := congrArg (f i) hc
      simp only [map_add, map_smul, smul_eq_mul, hzero, add_zero, map_zero] at hci
      have ci := (mul_eq_zero.mp hci).resolve_right hp.ne'
      rw [ci, zero_smul, zero_add] at hc
      intro j hj
      rcases mem_insert.mp hj with rfl | h
      · exact ci
      · exact hind c hc j h
    · intro x hx
      obtain ⟨z, hz⟩ := hdvd x hx
      have hy : supportedOnCols f s (x - z • u) := by
        intro j hj
        by_cases h : j = i
        · subst j
          simp [hz, mul_comm]
        · have hn : j ∉ insert i s := by simp [h, hj]
          simp [hu j hn, hx j hn]
      obtain ⟨c, hc⟩ := hspan _ hy
      refine ⟨Function.update c i z, ?_⟩
      rw [sum_insert hi, ai, Function.update_self, tail]
      have he : ∑ j ∈ s, Function.update c i z j • b j = ∑ j ∈ s, c j • b j := by
        apply sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
      rw [he, hc]
      abel

/-- Hermite reduction with common denominator coordinates in the original columns. -/
theorem hermiteBasisOfCoords (hD : 0 < D) (hH : 0 ≤ H)
    (hv : ∀ i k, |(v i : κ → ℤ) k| ≤ H)
    (diag : ∀ i j, f i (v j) = if i = j then D else 0)
    (expand : ∀ x : L, D • x = ∑ i, f i x • v i) :
    ∃ b : Module.Basis ι ℤ L, ∀ i k, |(b i : κ → ℤ) k| ≤ (Fintype.card ι : ℤ) * H := by
  obtain ⟨a, _, ha, hind, hspan⟩ := triangularCols hD hH hv diag expand univ
  have li : LinearIndependent ℤ a := by
    rw [Fintype.linearIndependent_iff]
    exact fun c hc j => hind c hc j (mem_univ j)
  have sp : ⊤ ≤ Submodule.span ℤ (Set.range a) := by
    intro x _
    obtain ⟨c, hc⟩ := hspan x (by intro j hj; exact (hj (mem_univ j)).elim)
    rw [← hc]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self j))
  refine ⟨Module.Basis.mk li sp, fun i k => ?_⟩
  simpa using ha i (mem_univ i) k

/-- L1214. Independent integral columns spanning up to multiples give a
bounded basis of the whole lattice, including its saturation when L is the
intersection of a rational subspace with the ambient integral lattice. -/
theorem hermiteBasisOfMultiples [Fintype κ] (hH : 0 ≤ H)
    (hv : ∀ i k, |(v i : κ → ℤ) k| ≤ H) (li : LinearIndependent ℤ v)
    (span : ∀ x : L, ∃ m : ℤ, 0 < m ∧ ∃ c : ι → ℤ, m • x = ∑ i, c i • v i) :
    ∃ b : Module.Basis ι ℤ L, ∀ i k, |(b i : κ → ℤ) k| ≤ (Fintype.card ι : ℤ) * H := by
  classical
  let β := Module.Free.ChooseBasisIndex ℤ L
  let B : Module.Basis β ℤ L := Module.Free.chooseBasis ℤ L
  let _ : Fintype β := Fintype.ofFinite β
  choose m hm h using fun j : β => span (B j)
  choose c hc using h
  let D := ∏ j, m j
  have hD : 0 < D := Finset.prod_pos fun j _ => hm j
  have div (j : β) : m j ∣ D := Finset.dvd_prod_of_mem m (mem_univ j)
  choose t ht using div
  let f : ι → L →ₗ[ℤ] ℤ := fun i => ∑ j, (t j * c j i) • B.coord j
  have expand (x : L) : D • x = ∑ i, f i x • v i := by
    calc
      D • x = D • ∑ j, B.repr x j • B j := by rw [B.sum_repr]
      _ = ∑ j, ∑ i, ((t j * c j i) * B.repr x j) • v i := by
        rw [Finset.smul_sum]
        apply sum_congr rfl
        intro j _
        rw [ht j, mul_comm (m j), mul_smul, smul_comm (m j), hc j,
          Finset.smul_sum, Finset.smul_sum]
        apply sum_congr rfl
        intro i _
        rw [← mul_smul, ← mul_smul]
        ring_nf
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [← Finset.sum_smul]
        simp [f, LinearMap.sum_apply]
  refine hermiteBasisOfCoords hD hH hv ?_ expand
  intro i j
  have he : ∑ k, (f k (v j) - if k = j then D else 0) • v k = 0 := by
    simp only [sub_smul, sum_sub_distrib, ← expand, ite_smul, zero_smul]
    simp
  exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp li) _ he i)

/-- Clear the denominators of one rational expansion at a time. -/
theorem hermiteBasisOfRationalExpansion [Fintype κ] (hH : 0 ≤ H)
    (hv : ∀ i k, |(v i : κ → ℤ) k| ≤ H) (li : LinearIndependent ℤ v)
    (span : ∀ x : L, ∃ c : ι → ℚ, ∀ k,
      ((x : κ → ℤ) k : ℚ) = ∑ i, c i * ((v i : κ → ℤ) k : ℚ)) :
    ∃ b : Module.Basis ι ℤ L, ∀ i k, |(b i : κ → ℤ) k| ≤ (Fintype.card ι : ℤ) * H := by
  apply hermiteBasisOfMultiples hH hv li
  intro x
  obtain ⟨c, hc⟩ := span x
  let m : ℤ := ∏ i, ((c i).den : ℤ)
  have hm : 0 < m := Finset.prod_pos fun i _ => by exact_mod_cast (c i).den_pos
  have div (j : ι) : ((c j).den : ℤ) ∣ m :=
    Finset.dvd_prod_of_mem (fun i => ((c i).den : ℤ)) (mem_univ j)
  choose t ht using div
  refine ⟨m, hm, fun i => (c i).num * t i, ?_⟩
  apply Subtype.ext
  funext k
  simp only [Submodule.coe_smul, Submodule.coe_sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul, hc k, Finset.mul_sum, Int.cast_sum]
  apply sum_congr rfl
  intro i _
  have hci : (m : ℚ) * c i = ((c i).num : ℚ) * (t i : ℚ) := by
    rw [ht i, Int.cast_mul, Int.cast_natCast]
    calc
      _ = (c i * ((c i).den : ℚ)) * (t i : ℚ) := by ring
      _ = _ := by rw [Rat.mul_den_eq_num]
  rw [← mul_assoc, hci, Int.cast_mul, Int.cast_mul]

end Q484.Stopping
