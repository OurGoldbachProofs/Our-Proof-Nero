import Q484.General.DenseSelection
import Q484.Scales.Negligible

namespace Q484.JointCrystal
open Q484.General Q484.Scales Filter

theorem curve_pool_tail {κ : Type} [Fintype κ] [DecidableEq κ]
    {e : κ} {x : κ → ℂ} {G : Set (κ → ℤ)} {k p b d : ℕ}
    {j q : ℕ → ℕ} {P : ℕ → Finset ℕ}
    (hb : 0 < b)
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e x G k p b d r (j r) (q r) (P r))
    (hp : ∀ᶠ r in atTop, P r ⊆ Q484.Main.primeWindowSet (window b r (j r))) :
    let F := fun r => stageSystem x G d (level b d) (cutoff b) r (j r)
    ∃ (Q : ℕ → ℕ) (S : ℕ → Finset ℕ),
      (∀ᶠ r in atTop, Q r = q r ∧ S r = P r) ∧
      (∀ᶠ r in atTop, DenseSelectedAt e x G k p b d r (j r) (Q r) (S r)) ∧
      (∀ r, ∀ l : ↥(S r), Fact l.val.Prime) ∧
      (∀ r, NeZero ((Q484.Main.sampledIndex (F r) (S r) (Q r))^k)) ∧
      (∀ r, ∀ l : ↥(S r), l.val ∣ (Q484.Main.sampledIndex (F r) (S r) (Q r))^k) ∧
      Tendsto (fun r => window b r (j r)) atTop atTop ∧
      ∀ᶠ r in atTop, ∀ l ∈ S r, window b r (j r) ≤ l := by
  intro F
  obtain ⟨n,hn⟩ := eventually_atTop.mp (sel.and hp)
  let Q := fun r => if n ≤ r then q r else 1
  let S := fun r => if n ≤ r then P r else ∅
  have tail : ∀ᶠ r in atTop, Q r = q r ∧ S r = P r := by
    filter_upwards [eventually_ge_atTop n] with r hr
    simp [Q,S,hr]
  refine ⟨Q,S,tail,?_,?_,?_,?_,window_top_stages hb (sel.mono fun _ h => h.stage),?_⟩
  · filter_upwards [tail,sel] with r he s
    rwa [he.1,he.2]
  · intro r l
    have h : l.val ∈ S r := l.property
    by_cases hr : n ≤ r
    · simp only [S, ite_eq_left hr] at h
      exact ⟨(Q484.Main.primeWindow_mem ((hn r hr).2 h)).2.2⟩
    · simp [S,hr] at h
  · intro r
    by_cases hr : n ≤ r
    · obtain ⟨_,_,_,_,_,hN,_⟩ := (hn r hr).1.sampling
      simp only [S,Q,ite_eq_left hr]
      exact ⟨Nat.ne_of_gt hN⟩
    · exact ⟨by simp [S,Q,hr,Q484.Main.sampledIndex]⟩
  · intro r
    by_cases hr : n ≤ r
    · obtain ⟨_,_,_,_,_,_,_,hd,_⟩ := (hn r hr).1.sampling
      intro l
      have hl : l.val ∈ P r := by simpa [S,hr] using l.property
      have hval : l.val ∣ (Q484.Main.sampledIndex (F r) (P r) (q r))^k := hd ⟨l.val,hl⟩
      rw [← show Q r = q r by simp [Q,hr], ← show S r = P r by simp [S,hr]] at hval
      exact hval
    · intro l
      have h := l.property
      simp [S,hr] at h
  · filter_upwards [tail,hp] with r he h l hl
    rw [he.2] at hl
    exact (Q484.Main.primeWindow_mem (h hl)).1.le

end Q484.JointCrystal



