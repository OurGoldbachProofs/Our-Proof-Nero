import Q484.Crystal.SliceZero
import Q484.Crystal.SliceTangent
import Q484.Crystal.SliceNormal
import Q484.Crystal.SliceDiscriminant

namespace Q484.Crystal
open Polynomial WeierstrassCurve

/-- A coordinate line transversal to all origin-preserving changes.
The j-map is required to be nonconstant, even when its derivative vanishes. -/
theorem slice_choice {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (W : WeierstrassCurve k) [W.IsElliptic] :
    ∃ (e : VariableChange k) (l : Fin 5),
      (∀ v, (∀ i : Fin 5, i ≠ l → sliceTangent (e • W) v i = 0) → v = 0) ∧
      (sliceLine (e • W) l).c₄^3 ≠ C (e • W).j * (sliceLine (e • W) l).Δ := by
  have hp := (Fact.out : p.Prime)
  by_cases h2 : p = 2
  · subst p
    have hz : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
    refine ⟨1,?_⟩
    let T := (1 : VariableChange k) • W
    by_cases ha : T.a₁ = 0
    · exact ⟨0,fun v => sliceTangent_two_a3 T v ha (slice_a₃_ne_zero T hz ha),
        slice_zero_two T hz ha⟩
    · exact ⟨4,fun v => sliceTangent_two_a1 T v ha,sliceLine_four_two T hz ha⟩
  have two : (2 : k) ≠ 0 := by
    have h : ¬ p ∣ 2 := fun d => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d)
    simpa using mt (CharP.cast_eq_zero_iff k p 2).mp h
  obtain ⟨e,ha,hc,hb⟩ := slice_normal W two
  refine ⟨e,?_⟩
  let T := e • W
  by_cases h3 : p = 3
  · subst p
    have hz : (3 : k) = 0 := by simpa using CharP.cast_eq_zero k 3
    by_cases h : T.a₂ = 0
    · exact ⟨1,fun v => sliceTangent_three_a4 T v ha hc h
        (slice_a₄_ne_zero T hz ha hc h),slice_zero_three T hz ha h⟩
    · exact ⟨4,fun v => sliceTangent_three_a2 T v ha hc h,sliceLine_four_three T hz ha h⟩
  have three : (3 : k) ≠ 0 := by
    have h : ¬ p ∣ 3 := fun d => h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp d)
    simpa using mt (CharP.cast_eq_zero_iff k p 3).mp h
  let : NeZero (2 : k) := ⟨two⟩
  let : NeZero (3 : k) := ⟨three⟩
  by_cases h : T.a₄ = 0
  · exact ⟨3,fun v => sliceTangent_large_a6 T v ha hc (hb three) h
      (slice_a₆_ne_zero T ha hc (hb three) h),slice_zero_short T two three ha (hb three) h⟩
  · exact ⟨4,fun v => sliceTangent_large_a4 T v ha hc (hb three) h,
      sliceLine_four_short T two three ha (hb three) h⟩

end Q484.Crystal

