import Q484.Stopping.PivotSize
import Q484.Stopping.RowBasis
import Q484.Stopping.ColumnBasis

namespace Q484.JointCrystal
open Q484.Stopping
variable {D I : Type} [Fintype I]

theorem intersection_bounded_minor (A : Matrix D I ℤ) :
    ∃ (n : ℕ) (r : Fin n → D) (e : Fin n ↪ I) (v : I → I → ℤ),
      let d := (Matrix.of fun i j => A (r i) (e j)).det
      d ≠ 0 ∧ (∀ b c : ℕ, Fintype.card I ≤ 2^c → (∀ l i, |A l i| ≤ (2:ℤ)^b) →
        d.natAbs ≤ 2^((c+b)*Fintype.card I) ∧
        ∀ j i, |v j i| ≤ (2:ℤ)^((c+b)*Fintype.card I+1)) ∧ ∀ (K : Type) [Field K], (d : K) ≠ 0 → ∀ y : I → K,
        y ∈ Submodule.span K (Set.range (fun j i => (v j i : K))) ↔
          ∀ l, ∑ i, (A l i : K) * y i = 0 := by
  classical
  obtain ⟨n,f,hf,hi,hs⟩ := rowBasis (Set.range (fun l => A l))
  obtain ⟨e,he⟩ := integralForm_column_basis f hi
  choose r hr using hf
  change ∀ i, A (r i) = f i at hr
  let M : Matrix (Fin n) I ℤ := Matrix.of f
  let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => f i (e j)
  let E : Matrix I (Fin n) ℤ := Matrix.of fun i j => if i = e j then 1 else 0
  have hE : M * E = B := by
    ext i j
    simp [Matrix.mul_apply,M,E,B]
  have hd : B.det ≠ 0 := by
    intro hz
    apply he
    change ((Int.castRingHom ℂ).mapMatrix B).det = 0
    rw [← RingHom.map_det,hz,map_zero]
  let C := E * B.adjugate
  let V : Matrix I I ℤ := B.det • (1 : Matrix I I ℤ) - C * M
  have hV : M * V = 0 := by
    dsimp only [V,C]
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc,hE,Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul,sub_self]
  have van (j : I) (l : D) : ∑ i, A l i * V i j = 0 := by
    have hm : (fun i => (V i j : ℂ)) ∈ equationSpace ℂ (Set.range (fun l => A l)) := by
      apply (rowBasis_equationSpace hs _).mpr
      intro a
      have h : ∑ i, f a i * V i j = 0 := congrArg (fun T => T a j) hV
      rw [integralForm_int_cast,h,Int.cast_zero]
    have hv := (equationSpace_iff _ _ _).mp hm (A l) (Set.mem_range_self l)
    rw [integralForm_int_cast] at hv
    exact_mod_cast hv
  refine ⟨n,r,e,fun j i => V i j,?_⟩
  have heq : (Matrix.of fun i j => A (r i) (e j)) = B := by
    ext i j
    exact congrFun (hr i) (e j)
  rw [heq]
  refine ⟨hd,?_,?_⟩
  · intro b c hc hA
    have hn : n ≤ Fintype.card I := by simpa using Fintype.card_le_of_embedding e
    have hM (a : Fin n) (j : I) : (M a j).natAbs ≤ 2^b := by
      have h := hA (r a) j
      rw [hr a,← Int.natCast_natAbs] at h
      change (f a j).natAbs ≤ 2^b
      exact_mod_cast h
    have hB (a t : Fin n) : (B a t).natAbs ≤ 2^b := hM a (e t)
    have hsiz : n.factorial * (2^b)^n ≤ 2^((c+b)*Fintype.card I) := by
      apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left (c+b) hn))
      rw [pow_mul,pow_add,mul_pow]
      exact Nat.mul_le_mul_right _ ((Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (hn.trans hc) n))
    have hdet := (stopping_minor_size B _ hB).trans hsiz
    refine ⟨hdet,?_⟩
    intro j i
    have h1 : |(B.det • (1 : Matrix I I ℤ)) i j| ≤ (2:ℤ)^((c+b)*Fintype.card I) := by
      rw [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
      split
      · rw [mul_one,← Int.natCast_natAbs]
        exact_mod_cast hdet
      · rw [mul_zero,abs_zero]; positivity
    have h2 : |(C * M) i j| ≤ (2:ℤ)^((c+b)*Fintype.card I) := by
      dsimp only [C]
      rw [Matrix.mul_assoc,Matrix.mul_apply]
      by_cases hx : ∃ a, i = e a
      · obtain ⟨a,rfl⟩ := hx
        simp only [E,Matrix.of_apply,e.injective.eq_iff,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
          Finset.mem_univ,if_true]
        rw [← Int.natCast_natAbs]
        exact_mod_cast (stopping_pivot_size B M _ hB hM a j).trans hsiz
      · push Not at hx
        simp [E,hx]
    change |(B.det • (1 : Matrix I I ℤ)) i j - (C * M) i j| ≤ _
    rw [pow_succ]
    exact (abs_sub _ _).trans (by linarith only [h1,h2])
  intro K _ hK y
  constructor
  · intro hy l
    have hle : Submodule.span K (Set.range (fun j i => (V i j : K))) ≤
        LinearMap.ker (integralForm K (A l)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      change integralForm K (A l) (fun i => (V i j : K)) = 0
      rw [integralForm_int_cast,van,Int.cast_zero]
    exact hle hy
  · intro hy
    have ident : (∑ j, y j • (fun i => (V i j : K))) = (B.det : K) • y := by
      funext i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,V,Matrix.sub_apply,
        Matrix.smul_apply,Matrix.one_apply,Matrix.mul_apply,Int.cast_sub,Int.cast_mul,
        Int.cast_sum,apply_ite,Int.cast_one,Int.cast_zero,mul_sub,Finset.sum_sub_distrib]
      have hz : (∑ j, y j * ∑ t, (C i t : K) * (M t j : K)) = 0 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro t _
        calc
          _ = (C i t : K) * ∑ j, (A (r t) j : K) * y j := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            rw [hr t]
            simp only [M,Matrix.of_apply]
            ring
          _ = 0 := by rw [hy,mul_zero]
      rw [hz,sub_zero]
      simp [mul_ite,mul_comm]
    rw [← inv_smul_smul₀ hK y, ← ident]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

theorem matrix_intersection_minor (A : Matrix D I ℤ) :
    ∃ (n : ℕ) (r : Fin n → D) (e : Fin n ↪ I) (v : I → I → ℤ),
      let d := (Matrix.of fun i j => A (r i) (e j)).det
      d ≠ 0 ∧ ∀ (K : Type) [Field K], (d : K) ≠ 0 → ∀ y : I → K,
        y ∈ Submodule.span K (Set.range (fun j i => (v j i : K))) ↔
          ∀ l, ∑ i, (A l i : K) * y i = 0 := by
  obtain ⟨n,r,e,v,hd,_,h⟩ := intersection_bounded_minor A
  exact ⟨n,r,e,v,hd,h⟩

theorem matrix_intersection_size (A : Matrix D I ℤ) (b c : ℕ)
    (hc : Fintype.card I ≤ 2^c) (hA : ∀ l i, |A l i| ≤ (2:ℤ)^b) :
    ∃ (d : ℤ) (v : I → I → ℤ), d ≠ 0 ∧ d.natAbs ≤ 2^((c+b)*Fintype.card I) ∧
      (∀ j i, |v j i| ≤ (2:ℤ)^((c+b)*Fintype.card I+1)) ∧
      ∀ (K : Type) [Field K], (d : K) ≠ 0 → ∀ y : I → K,
        y ∈ Submodule.span K (Set.range (fun j i => (v j i : K))) ↔
          ∀ l, ∑ i, (A l i : K) * y i = 0 := by
  obtain ⟨n,r,e,v,hd,hb,h⟩ := intersection_bounded_minor A
  exact ⟨_,v,hd,(hb b c hc hA).1,(hb b c hc hA).2,h⟩

theorem matrix_intersection (A : Matrix D I ℤ) :
    ∃ (d : ℤ) (v : I → I → ℤ), d ≠ 0 ∧
      ∀ (K : Type) [Field K], (d : K) ≠ 0 → ∀ y : I → K,
        y ∈ Submodule.span K (Set.range (fun j i => (v j i : K))) ↔
          ∀ l, ∑ i, (A l i : K) * y i = 0 := by
  obtain ⟨n,r,e,v,h⟩ := matrix_intersection_minor A
  exact ⟨_,v,h⟩

end Q484.JointCrystal


