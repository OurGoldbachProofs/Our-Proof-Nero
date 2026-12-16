import Q484.Mixed.Independence

namespace Q484.Rank
open Matrix

variable {K L : Type*} [Field K] [Field L] [CharZero L] {t : ℕ}

private theorem product_kernel (f : Kˣ →* Multiplicative L) (u : Kˣ)
    (hker : ∀ y, f y = 1 ↔ ∃ (n : ℕ) (m : ℤ), 0 < n ∧ y ^ n = u ^ m)
    (a : Fin t → Kˣ) (v : Fin t → ℤ) :
    (∑ i, (v i : ℚ) • (f (a i)).toAdd) = 0 ↔
      ∃ (n : ℕ) (m : ℤ), 0 < n ∧ (∏ i, a i ^ v i) ^ n = u ^ m := by
  rw [← hker, ← Multiplicative.toAdd.injective.eq_iff, map_prod]
  simp only [map_zpow]
  change _ ↔ (∑ i, v i • (f (a i)).toAdd) = 0
  simp only [
    zsmul_eq_mul]
  simp only [Algebra.smul_def, map_intCast]

theorem independent_columns (f : Kˣ →* Multiplicative L) (u : Kˣ)
    (hker : ∀ y, f y = 1 ↔ ∃ (n : ℕ) (m : ℤ), 0 < n ∧ y ^ n = u ^ m)
    (a : Fin t → Kˣ) :
    ∃ (s : ℕ) (e : Fin s ↪ Fin t) (B : Matrix (Fin t) (Fin s) ℚ),
      Mixed.independentModP u (a ∘ e) ∧ B.rank = s ∧
      (∀ i, (f (a i)).toAdd = ∑ j, algebraMap ℚ L (B i j) * (f (a (e j))).toAdd) ∧
      ∀ v : Fin t → ℤ, (fun i => (v i : ℚ)) ᵥ* B = 0 ↔
        ∃ (n : ℕ) (m : ℤ), 0 < n ∧ (∏ i, a i ^ v i) ^ n = u ^ m := by
  classical
  let x := fun i => (f (a i)).toAdd
  obtain ⟨J, b, hb, hs, hi⟩ := exists_linearIndependent' ℚ x
  let : Fintype J := Fintype.ofInjective b hb
  let s := Fintype.card J
  let d : Fin s ≃ J := (Fintype.equivFin J).symm
  let e : Fin s ↪ Fin t := ⟨b ∘ d, hb.comp d.injective⟩
  let y := x ∘ e
  have hy : LinearIndependent ℚ y := hi.comp d d.injective
  have he : Set.range y = Set.range (x ∘ b) := by
    change Set.range ((x ∘ b) ∘ d) = _
    rw [Set.range_comp, d.surjective.range_eq, Set.image_univ]
  have hx (i) : x i ∈ Submodule.span ℚ (Set.range y) := by
    rw [he, hs]
    exact Submodule.subset_span ⟨i, rfl⟩
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hx i)
  let B : Matrix (Fin t) (Fin s) ℚ := Matrix.of c
  have hB (i) : ∑ j, B i j • y j = x i := hc i
  refine ⟨s, e, B, ?_, ?_, ?_, ?_⟩
  · intro v n hn m hm
    have hz := (product_kernel f u hker (a ∘ e) v).mpr ⟨n, m, hn, hm⟩
    funext i
    exact_mod_cast Fintype.linearIndependent_iff.mp hy (fun i => (v i : ℚ)) hz i
  · have hid : B.submatrix e id = 1 := by
      ext i j
      have hz : ∑ k, (B (e i) k - (1 : Matrix (Fin s) (Fin s) ℚ) i k) • y k = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, hB]
        simp [Matrix.one_apply, y]
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hy _ hz j)
    refine le_antisymm (by simpa using B.rank_le_card_width) ?_
    simpa [hid] using Matrix.rank_submatrix_le B (⇑e) id
  · intro i
    simpa only [Algebra.smul_def, y, Function.comp_apply, x] using (hB i).symm
  · intro v
    rw [← product_kernel f u hker a v]
    let w := fun i => (v i : ℚ)
    have hw : ∑ j, (w ᵥ* B) j • y j = ∑ i, w i • x i := by
      simp only [Matrix.vecMul, dotProduct, Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, hB]
    change w ᵥ* B = 0 ↔ ∑ i, w i • x i = 0
    rw [← hw]
    exact ⟨fun h => by simp [h], fun h => funext (Fintype.linearIndependent_iff.mp hy _ h)⟩

end Q484.Rank
