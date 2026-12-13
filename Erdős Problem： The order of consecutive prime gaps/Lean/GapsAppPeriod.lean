import GapsAppBase
import GapsAppPeriodCore
open Filter
namespace GapsApp
theorem period {D : ℕ → ℕ} {k : ℕ} (hk : 0 < k) (hd : ∀ᶠ n in atTop, good D k n)
    (hs : (recurrent D k).ncard < k) :
    ∃ p : ℕ, 0 < p ∧ ∀ᶠ n in atTop, D n < D (n+p) := by
  classical
  have hr : ∀ᶠ n in atTop, ∀ q : Fin k → Fin k → Prop,
      good D k n → pattern D k n = q → q ∈ recurrent D k := by
    rw [eventually_all]
    intro q
    by_cases h : q ∈ recurrent D k
    · exact Eventually.of_forall fun _ _ _ => h
    have hq : ∀ᶠ n in atTop, ¬ (good D k n ∧ pattern D k n = q) := by
      unfold recurrent at h
      simp only [Set.mem_setOf_eq, Filter.Frequently] at h
      exact not_not.mp h
    exact hq.mono fun n hn g e => (hn ⟨g,e⟩).elim
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hd.and hr)
  by_contra bad
  have distinct : ∀ n ≥ N, ∀ i < k, ∀ j < k, i ≠ j → D (n+i) ≠ D (n+j) := by
    intro n hn i hi j hj ne eq
    have f : (⟨i,hi⟩ : Fin k) = ⟨j,hj⟩ := (hN n hn).1 eq
    exact ne (congrArg Fin.val f)
  obtain ⟨S,card,large,inj⟩ := Period.representatives hk distinct bad
  have sub : (↑(S.image (pattern D k)) : Set (Fin k → Fin k → Prop)) ⊆ recurrent D k := by
    intro q hq
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hq
    exact (hN n (large n hn)).2 _ (hN n (large n hn)).1 rfl
  have le := Set.ncard_le_ncard sub
  rw [Set.ncard_coe_finset,Finset.card_image_of_injOn,card] at le
  · exact hs.not_ge le
  · intro x hx y hy e
    apply inj x hx y hy
    intro i hi j hj
    exact Iff.of_eq (congrFun (congrFun e ⟨i,hi⟩) ⟨j,hj⟩)

#print axioms period
end GapsApp
