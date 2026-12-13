import GapsAppBase
import GapsAppCyclicLog
open Filter Topology
namespace GapsApp

theorem eventual_good_offsets (D : ℕ → ℕ)
    (hd : ∀ h : ℕ, 0 < h → ∀ᶠ n in atTop, D n ≠ D (n+h)) (l : ℕ) :
    ∀ᶠ n in atTop, good D l n := by
  have aux : ∀ᶠ n in atTop, ∀ i j : Fin l, i < j → D (n+i.val) ≠ D (n+j.val) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i < j
    · filter_upwards [(tendsto_add_atTop_nat i.val).eventually
        (hd (j.val-i.val) (by omega))] with n hn
      rw [show n+i.val+(j.val-i.val)=n+j.val by omega] at hn
      exact fun _ => hn
    · exact Eventually.of_forall fun _ h => (hij h).elim
  filter_upwards [aux] with n h i j he
  rcases lt_trichotomy i j with hij|hij|hij
  · exact (h i j hij he).elim
  · exact hij
  · exact (h j i hij he.symm).elim

theorem cyclic_of_residue (k : ℕ) (hk : 0 < k) (D : ℕ → ℕ)
    (hp : ∀ n, 0 < D n)
    (hl : Tendsto (fun n : ℕ => (D n : ℝ) / Real.log n) atTop (𝓝 1))
    (hd : ∀ h : ℕ, 0 < h → ∀ᶠ n in atTop, D n ≠ D (n+h))
    (ho : ∀ h : ℕ, 0 < h → h < k → ∀ᶠ n in atTop, D n < D (n+h) ↔ n%k < (n+h)%k) :
    ∃ D : ℕ → ℕ, (∀ n, 0 < D n) ∧
      Tendsto (fun n : ℕ => (D n : ℝ) / Real.log n) atTop (𝓝 1) ∧
      (∀ l : ℕ, ∀ᶠ n in atTop, good D l n) ∧ (occurs D k).ncard ≤ k := by
  have aux : ∀ᶠ n in atTop, ∀ i j : Fin k, i < j →
      (D (n+i.val) < D (n+j.val) ↔ (n+i.val)%k < (n+j.val)%k) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i < j
    · filter_upwards [(tendsto_add_atTop_nat i.val).eventually
        (ho (j.val-i.val) (by omega) (by omega))] with n hn
      rw [show n+i.val+(j.val-i.val)=n+j.val by omega] at hn
      exact fun _ => hn
    · exact Eventually.of_forall fun _ h => (hij h).elim
  obtain ⟨N,hN⟩ := eventually_atTop.1 (aux.and (eventual_good_offsets D hd k))
  let E := fun n : ℕ => D (n+N)
  refine ⟨E,fun _ => hp _,cyclic_shift_log N D hl,?_,?_⟩
  · intro l
    filter_upwards [(tendsto_add_atTop_nat N).eventually (eventual_good_offsets D hd l)] with n hn
    simpa only [good,E, Nat.add_right_comm n N] using hn
  have same (n : ℕ) : pattern E k n = pattern E k (n%k) := by
    have h := hN (n+N) (by omega)
    have h' := hN (n%k+N) (by omega)
    have cmp (i j : Fin k) (ij : i < j) :
        D (n+N+i.val) < D (n+N+j.val) ↔ D (n%k+N+i.val) < D (n%k+N+j.val) := by
      rw [h.1 i j ij,h'.1 i j ij]
      simp only [Nat.add_assoc, Nat.mod_add_mod]
    funext i j
    apply propext
    simp only [pattern,E,Nat.add_right_comm n i.val N,Nat.add_right_comm n j.val N,
      Nat.add_right_comm (n%k) i.val N,Nat.add_right_comm (n%k) j.val N]
    rcases lt_trichotomy i j with hij|hij|hij
    · exact cmp i j hij
    · subst j; simp
    · have ne : D (n+N+i.val) ≠ D (n+N+j.val) := fun e => hij.ne (h.2 e).symm
      have ne' : D (n%k+N+i.val) ≠ D (n%k+N+j.val) := fun e => hij.ne (h'.2 e).symm
      have rev := cmp j i hij
      omega
  let f := fun i : Fin k => pattern E k i.val
  have sub : occurs E k ⊆ f '' Set.univ := by
    rintro p ⟨n,_,rfl⟩
    exact ⟨⟨_,Nat.mod_lt n hk⟩,Set.mem_univ _,(same n).symm⟩
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_image_le (f := f) (Set.finite_univ : (Set.univ : Set (Fin k)).Finite)).trans (by simp [Nat.card_eq_fintype_card]))
#print axioms cyclic_of_residue
end GapsApp
