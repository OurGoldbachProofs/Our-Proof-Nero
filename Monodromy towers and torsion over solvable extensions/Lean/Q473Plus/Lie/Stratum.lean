import Q473Plus.Lie.Jacobian

namespace Q473Plus.Lie.Greenberg

variable {X R W : Type*} [CommRing R] [IsDomain R]
variable {S : Type*} [CommRing S]

/-- A witness consists of the integral numerator after multiplication by p^s.
The residual and splitting equations are homogenized to degree two. -/
def Witness (π : S) (detect residual split : X → ℕ → W → S) (x : X) (s : ℕ) (w : W) :=
  (detect x s w ∣ π^(2*s)) ∧ π^(12*s) ∣ residual x s w ∧ π^(6*s) ∣ split x s w

theorem keep_detection {π a b : S} (unit : ∀ z, IsUnit (1 + π*z))
    {m n : ℕ} (h : m+1 ≤ n) (hd : π^n ∣ a-b) (hb : b ∣ π^m) :
    a ∣ π^m := by
  obtain ⟨u,hu⟩ := hb
  obtain ⟨v,hv⟩ := (pow_dvd_pow π h).trans hd
  have eq : a = b * (1 + π*(u*v)) := by
    rw [pow_succ,hu] at hv
    rw [← sub_add_cancel a b, hv]
    ring
  obtain ⟨w,hw⟩ := unit (u*v)
  refine ⟨(↑w⁻¹ : S)*u,?_⟩
  rw [eq,← hw,hu,mul_assoc,← mul_assoc (↑w : S),Units.mul_inv,one_mul]

theorem transfer {π a b : S} {m n : ℕ} (hle : m ≤ n) (hd : π^n ∣ a-b) :
    π^m ∣ a ↔ π^m ∣ b := by
  have h := (pow_dvd_pow π hle).trans hd
  exact ⟨fun ha => by simpa using dvd_sub ha h, fun hb => by simpa using dvd_add h hb⟩

theorem stratum (p : R) (π : S) (unit : ∀ z, IsUnit (1 + π*z)) (near : ℕ → X → X → Prop)
    (F : Set (X → R)) (q f : X → R) (detect residual split : X → ℕ → W → S)
    (hf : ∀ n x y, near n x y → p^n ∣ f x - f y)
    (stable : ∀ n x y, near n x y → ∀ s w,
      π^n ∣ detect x s w - detect y s w ∧
      π^n ∣ residual x s w - residual y s w ∧
      π^n ∣ split x s w - split y s w)
    {A c d : ℕ} (hc : 0 < c)
    (approx : Lifts p near (insert q F) A)
    (closed : ∀ t y, (∀ g ∈ insert q F, g y = 0) → (¬ p^(t+1) ∣ f y) →
      ∃ s w, 1 ≤ s ∧ s ≤ c*(t+1) ∧ Witness π detect residual split y s w)
    (generic : ∀ t x, (∀ g ∈ F, g x = 0) → (¬ p^(t+1) ∣ f x) →
      (¬ p^(A*(20*(c*(t+1)))) ∣ q x) →
      ∃ s w, 1 ≤ s ∧ s ≤ d*(t+1) ∧ (detect x s w ∣ π^(2*s)) ∧
        residual x s w = 0 ∧ split x s w = 0)
    (t : ℕ) (x : X) (hx : ∀ g ∈ F, g x = 0) (hfx : ¬ p^(t+1) ∣ f x) :
    ∃ s w, 1 ≤ s ∧ s ≤ max c d * (t+1) ∧ Witness π detect residual split x s w := by
  by_cases hq : p^(A*(20*(c*(t+1)))) ∣ q x
  · have ht : t+1 ≤ c*(t+1) := Nat.le_mul_of_pos_left _ hc
    obtain ⟨y, hy, hz⟩ := approx (20*(c*(t+1))) (by omega) x (by
      intro g hg
      rcases Set.mem_insert_iff.mp hg with rfl | hg
      · exact hq
      · rw [hx g hg]; exact dvd_zero _)
    have hfy := mt (transfer (show t+1 ≤ 20*(c*(t+1)) by omega) (hf _ _ _ hy)).mpr hfx
    obtain ⟨s,w,hs,hb,hd,hr,hi⟩ := closed t y hz hfy
    obtain ⟨h₁,h₂,h₃⟩ := stable _ _ _ hy s w
    refine ⟨s,w,hs,hb.trans (Nat.mul_le_mul_right _ (le_max_left _ _)), ?_, ?_, ?_⟩
    · exact keep_detection unit (by omega) h₁ hd
    · exact (transfer (show 12*s ≤ 20*(c*(t+1)) by omega) h₂).mpr hr
    · exact (transfer (show 6*s ≤ 20*(c*(t+1)) by omega) h₃).mpr hi
  · obtain ⟨s,w,hs,hb,hd,hr,hi⟩ := generic t x hx hfx hq
    exact ⟨s,w,hs,hb.trans (Nat.mul_le_mul_right _ (le_max_right _ _)),hd,
      by rw [hr]; exact dvd_zero _, by rw [hi]; exact dvd_zero _⟩

end Q473Plus.Lie.Greenberg
