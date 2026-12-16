import Q473Plus.Lie.ApproxTree
import Q473Plus.Lie.Radical

namespace Q473Plus.Lie.Greenberg.ApproxTree
variable {A D : Type} [CommRing A] [DecidableEq A]
    {p : ℕ} [hp : Fact p.Prime]

theorem remove_constant (ev : A →+* ℤ_[p]) (F : Finset A) {g : A}
    (n k m : ℕ) (u : Expression A) (hu : u.value F = ((n+1 : ℕ) : A)*g)
    (hk : n+2+m ≤ k) (hx : ∀ a ∈ F, (p : ℤ_[p])^k ∣ ev a) :
    (p : ℤ_[p])^m ∣ ev g := by
  have h := Expression.deep F ev _ _ hx u
  rw [hu,map_mul,map_natCast] at h
  exact (split_mul PadicInt.prime_p (n+2) m ((pow_dvd_pow _ hk).trans h)).resolve_left
    (natPadic (Nat.succ_pos n))

theorem verified (test : Finset A → A → D → Bool) (f : A)
    (ev : A →+* ℤ_[p]) (goal : ℕ → Prop)
    (op : ∀ G q d, test G q d = true → ∀ s : ℕ, 0 < s →
      (∀ a ∈ G, (p : ℤ_[p])^(12*s) ∣ ev a) →
      (¬ (p : ℤ_[p])^s ∣ ev q) → goal s)
    (T : ApproxTree A D) (F : Finset A) (cert : check test f F T = true)
    (t : ℕ) (hf : ¬ (p : ℤ_[p])^(t+1) ∣ ev f)
    (hx : ∀ a ∈ F, (p : ℤ_[p])^(threshold T*(t+1)) ∣ ev a) :
    ∃ s, 1 ≤ s ∧ s ≤ threshold T*(t+1) ∧ goal s := by
  induction T generalizing F with
  | vanish n u =>
    simp only [check,decide_eq_true_eq] at cert
    apply (hf (remove_constant ev F n _ _ u cert ?_ hx)).elim
    rw [threshold,add_mul]
    have h := Nat.le_mul_of_pos_right n (show 0 < t+1 by omega)
    omega
  | chart q d l ih =>
    simp only [check,Bool.and_eq_true] at cert
    rw [threshold,mul_assoc] at hx ⊢
    have hpos := Nat.mul_pos (positive l) (show 0 < t+1 by omega)
    by_cases hq : (p : ℤ_[p])^(threshold l * (t+1)) ∣ ev q
    · obtain ⟨s,hs,hb,hg⟩ := ih (insert q F) cert.2 (by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hq
        · exact (pow_dvd_pow _ (by omega : threshold l*(t+1) ≤ 12*(threshold l*(t+1)))).trans
            (hx a ha))
      exact ⟨s,hs,by omega,hg⟩
    · exact ⟨_,hpos,by omega,op F q d cert.1 _ hpos hx hq⟩
  | branch a b n u l r il ir =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at cert
    rw [threshold,add_mul,mul_assoc] at hx ⊢
    let m := max (threshold l) (threshold r) * (t+1)
    have h₁ : threshold l*(t+1) ≤ m := Nat.mul_le_mul_right _ (le_max_left _ _)
    have h₂ : threshold r*(t+1) ≤ m := Nat.mul_le_mul_right _ (le_max_right _ _)
    have hn := Nat.le_mul_of_pos_right (n+2) (show 0 < t+1 by omega)
    have h := remove_constant ev F n _ (m+m) u cert.1.1 (by unfold m; omega) hx
    rw [map_mul] at h
    have weaken (y : A) (hy : (p : ℤ_[p])^m ∣ ev y) (k : ℕ) (hk : k ≤ m) :
        ∀ a ∈ insert y F, (p : ℤ_[p])^k ∣ ev a := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact (pow_dvd_pow _ hk).trans hy
      · exact (pow_dvd_pow _ (show k ≤ 2*m+(n+2)*(t+1) by omega)).trans (hx z hz)
    rcases split_mul PadicInt.prime_p m m h with ha | hb
    · obtain ⟨s,hs,hl,hg⟩ := il _ cert.1.2 (weaken _ ha _ h₁)
      exact ⟨s,hs,by unfold m at *; omega,hg⟩
    · obtain ⟨s,hs,hr,hg⟩ := ir _ cert.2 (weaken _ hb _ h₂)
      exact ⟨s,hs,by unfold m at *; omega,hg⟩
end Q473Plus.Lie.Greenberg.ApproxTree

