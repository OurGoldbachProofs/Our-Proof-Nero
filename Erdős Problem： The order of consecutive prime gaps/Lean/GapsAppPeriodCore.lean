import Mathlib
open Filter
namespace GapsApp.Period
variable {D : ℕ → ℕ} {k t N a b : ℕ}

def Rel (D : ℕ → ℕ) (t a b : ℕ) :=
  ∀ i < t, ∀ j < t, D (a+i) < D (a+j) ↔ D (b+i) < D (b+j)

theorem Rel.cut (e : Rel D (t+1) a b) : Rel D t a b :=
  fun i hi j hj => e i (by omega) j (by omega)

theorem Rel.shift (e : Rel D (t+1) a b) : Rel D t (a+1) (b+1) := by
  intro i hi j hj
  simpa only [Nat.add_assoc] using e (1+i) (by omega) (1+j) (by omega)

theorem loop (hd : ∀ n ≥ N, ∀ i < k, ∀ j < k, i ≠ j → D (n+i) ≠ D (n+j))
    (lt : t < k) (ha : N ≤ a) (hb : a < b) (delta : b ≤ a+t)
    (he : Rel D t a b)
    (det : ∀ x ≥ N, ∀ y ≥ N, Rel D t x y → Rel D (t+1) x y) :
    ∃ p : ℕ, 0 < p ∧ ∀ᶠ n in atTop, D n < D (n+p) := by
  let p := b-a
  have hp : 0 < p := by unfold p; omega
  have pt : p ≤ t := by unfold p; omega
  have rep : ∀ n ≥ a, Rel D (t+1) n (n+p) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [show a+p = b by unfold p; omega]; exact det _ ha _ (by omega) he
    | succ n hn ih =>
      rw [show n+1+p = n+p+1 by omega]
      exact det _ (by omega) _ (by omega) ih.shift
  refine ⟨p,hp,eventually_atTop.2 ⟨a,?_⟩⟩
  intro n hn
  by_contra bad
  have drop : ∀ m ≥ n, ¬D m < D (m+p) → D (m+p) < D m ∧ ¬D (m+p) < D (m+p+p) := by
    intro m hm h
    have ne := hd m (by omega) 0 (by omega) p (by omega) (by omega)
    have r := rep m (by omega) 0 (by omega) p (by omega)
    simp only [Nat.add_zero] at ne r
    exact ⟨by omega,mt r.mpr h⟩
  have desc : ∀ j : ℕ, ∃ m ≥ n, D m + j ≤ D n ∧ ¬D m < D (m+p) := by
    intro j
    induction j with
    | zero => exact ⟨n,le_rfl,by omega,bad⟩
    | succ j ih =>
      obtain ⟨m,hm,bound,h⟩ := ih
      obtain ⟨dec,more⟩ := drop _ hm h
      exact ⟨m+p,by omega,by omega,more⟩
  obtain ⟨_,_,h,_⟩ := desc (D n + 1)
  omega

theorem representatives (hk : 0 < k)
    (hd : ∀ n ≥ N, ∀ i < k, ∀ j < k, i ≠ j → D (n+i) ≠ D (n+j))
    (bad : ¬∃ p : ℕ, 0 < p ∧ ∀ᶠ n in atTop, D n < D (n+p)) :
    ∃ S : Finset ℕ, S.card = k ∧ (∀ n ∈ S, N ≤ n) ∧
      ∀ x ∈ S, ∀ y ∈ S, Rel D k x y → x = y := by
  suffices ∀ t : ℕ, 1 ≤ t → t ≤ k →
      ∃ S : Finset ℕ, S.card = t ∧ (∀ n ∈ S, N ≤ n) ∧
      ∀ x ∈ S, ∀ y ∈ S, Rel D t x y → x = y from this k hk le_rfl
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro _
    exact ⟨{N},by simp,by simp,by simp⟩
  | succ t ht ih =>
    intro htk
    obtain ⟨S,card,large,inj⟩ := ih (by omega)
    have fresh : ∃ z ≥ N, ∀ x ∈ S, ¬Rel D (t+1) z x := by
      by_contra! none
      choose! f hf eq using none
      have det : ∀ x ≥ N, ∀ y ≥ N, Rel D t x y → Rel D (t+1) x y := by
        intro x hx y hy r
        have h : f x = f y := inj _ (hf x hx) _ (hf y hy) (fun i hi j hj =>
          ((eq x hx).cut i hi j hj).symm.trans ((r i hi j hj).trans ((eq y hy).cut i hi j hj)))
        intro i hi j hj
        have e := eq x hx i hi j hj
        rw [h] at e
        exact e.trans (eq y hy i hi j hj).symm
      have count : S.card < (Finset.Icc N (N+t)).card := by rw [Nat.card_Icc]; omega
      obtain ⟨x,hx,y,hy,ne,fe⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to count
        (f := f) (fun i hi => hf i (Finset.mem_Icc.mp hi).1)
      rw [Finset.mem_Icc] at hx hy
      have r : Rel D t x y := by
        intro i hi j hj
        have e := (eq x hx.1).cut i hi j hj
        rw [fe] at e
        exact e.trans ((eq y hy.1).cut i hi j hj).symm
      rcases lt_or_gt_of_ne ne with h|h
      · exact bad (loop hd htk hx.1 h (by omega) r det)
      · exact bad (loop hd htk hy.1 h (by omega)
          (fun i hi j hj => (r i hi j hj).symm) det)
    obtain ⟨z,hz,new⟩ := fresh
    have nz : z ∉ S := fun h => new z h (fun _ _ _ _ => Iff.rfl)
    refine ⟨insert z S,by rw [Finset.card_insert_of_notMem nz,card],?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|h
      · exact hz
      · exact large _ h
    · intro x hx y hy e
      rcases Finset.mem_insert.mp hx with rfl|a <;> rcases Finset.mem_insert.mp hy with rfl|b
      · rfl
      · exact (new _ b e).elim
      · exact (new _ a (fun i hi j hj => (e i hi j hj).symm)).elim
      · exact inj x a y b e.cut

#print axioms representatives
end GapsApp.Period
