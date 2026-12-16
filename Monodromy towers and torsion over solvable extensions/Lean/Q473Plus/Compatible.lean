import Q473Plus.Glue

namespace Q473Plus
open Filter
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
variable {F : ℕ → AddSubgroup A} {G : ℕ → AddSubgroup B}

theorem compatibleLimits [∀ i, Finite (F i)] [∀ i, Finite (G i)]
    (approx : ∀ n : ℕ, ∃ e : ∀ i, F i ≃+ G i,
      ∀ i j, i ≤ n → j ≤ n → ∀ (x : F i) (y : F j), x.val = y.val →
        (e i x).val = (e j y).val) :
    ∃ e : ∀ i, F i ≃+ G i, ∀ i j (x : F i) (y : F j), x.val = y.val →
        (e i x).val = (e j y).val := by
  classical
  choose s hs using approx
  letI : ∀ i, Finite (F i ≃+ G i) := fun i =>
    Finite.of_injective (fun e : F i ≃+ G i => (e : F i → G i))
      (fun _ _ he => AddEquiv.ext (congrFun he))
  obtain ⟨φ,e,hφ,hlim⟩ := Q473.Limit.exists_stabilizing_subseq s
  refine ⟨e, fun i j x y he => ?_⟩
  obtain ⟨k,hki,hkj,hi,hj⟩ := ((hlim i).and ((hlim j).and
    ((hφ.tendsto_atTop.eventually (eventually_ge_atTop i)).and
      (hφ.tendsto_atTop.eventually (eventually_ge_atTop j))))).exists
  rw [← hki, ← hkj]
  exact hs (φ k) i j hi hj x y he

end Q473Plus
