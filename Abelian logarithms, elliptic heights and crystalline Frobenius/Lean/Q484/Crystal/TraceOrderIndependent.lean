import Q484.Crystal.TraceOrderIndex
import Q484.Crystal.TraceOrderMinimal

namespace Q484.Crystal
variable {L U D I : Type*} [Field L] [Field U] [Field D] [Algebra D U] [Algebra L U]
    [DecidableEq I] [Fintype I]

theorem trace_order_independent (i₀ : I) (F : I → U →ₐ[L] LaurentSeries L)
    (b : Option I → U) (nz : ∀ j, b j ≠ 0)
    (lb : ∀ i j, tracePoleIndex i₀ i j ≤ (F i (b j)).order)
    (eq : ∀ i j, tracePoleIndex i₀ i j < 0 → (F i (b j)).order = tracePoleIndex i₀ i j)
    (n : ℤ) (hn : 2 ≤ n) (v : D → ℤ)
    (ord : ∀ i z, (F i (algebraMap D U z)).order = n * v z) :
    LinearIndependent D b := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c he k
  by_contra hk
  let s := Finset.univ.filter (fun j => c j ≠ 0)
  have hs : s.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  obtain ⟨i,j,hj,neg,hmin⟩ := trace_order_index i₀ (fun t => v (c t)) s hs n hn
  let f := fun t => F i (c t • b t)
  have nc (t) (ht : t ∈ s) : algebraMap D U (c t) ≠ 0 :=
    fun h => (Finset.mem_filter.mp ht).2 ((algebraMap D U).injective (h.trans (map_zero _).symm))
  have ne (t) (ht : t ∈ s) : f t ≠ 0 := by
    unfold f
    rw [Algebra.smul_def,map_mul]
    exact mul_ne_zero (fun h => nc t ht ((F i).injective (h.trans (map_zero _).symm)))
      (fun h => nz t ((F i).injective (h.trans (map_zero _).symm)))
  have val (t) (ht : t ∈ s) : (f t).order = n * v (c t) + (F i (b t)).order := by
    unfold f
    have ha : F i (algebraMap D U (c t)) ≠ 0 :=
      fun h => nc t ht ((F i).injective (h.trans (map_zero (F i)).symm))
    have hb : F i (b t) ≠ 0 :=
      fun h => nz t ((F i).injective (h.trans (map_zero (F i)).symm))
    rw [Algebra.smul_def,map_mul,HahnSeries.order_mul ha hb,ord]
  have m : ∑ t ∈ Finset.univ, f t ≠ 0 := by
    refine trace_order_minimal _ f j (Finset.mem_univ _) (ne j hj) ?_
    intro t _ ht
    by_cases h : c t = 0
    · exact Or.inl (by simp [f,h])
    have hts : t ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    right
    rw [val j hj,val t hts,eq i j neg]
    exact (hmin t hts ht).trans_le (add_le_add le_rfl (lb i t))
  apply m
  simpa only [f,map_sum,map_zero] using congrArg (F i) he

theorem trace_order_one [Module.Finite D U] (i₀ : I)
    (F : I → U →ₐ[L] LaurentSeries L) (b : Option I → U) (nz : ∀ j, b j ≠ 0)
    (pole : ∀ i j, tracePoleIndex i₀ i j ≤ (F i (b j)).order ∧
      (tracePoleIndex i₀ i j < 0 → (F i (b j)).order = tracePoleIndex i₀ i j))
    (n : ℤ) (hn : 0 < n) (v : D → ℤ)
    (ord : ∀ i z, (F i (algebraMap D U z)).order = n * v z)
    (degree : Module.finrank D U = Nat.card I) : n = 1 := by
  by_contra h
  have hi := trace_order_independent i₀ F b nz (fun i j => (pole i j).1)
    (fun i j => (pole i j).2) n (by omega) v ord
  have hc := hi.fintype_card_le_finrank
  rw [Fintype.card_option,degree,Nat.card_eq_fintype_card] at hc
  omega

end Q484.Crystal



