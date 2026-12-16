import Mathlib

namespace Q473Plus.Elliptic

variable {F : Type*} [Field F]

theorem irreducible (W : Submodule F (F × F)) (c : F) (hc : c ≠ 0)
    (upper : ∀ v ∈ W, (v.1 + c*v.2, v.2) ∈ W)
    (lower : ∀ v ∈ W, (v.1, v.2 + c*v.1) ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases h : W = ⊥
  · exact .inl h
  right
  obtain ⟨⟨x,y⟩,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have left (a b : F) (hab : (a,b) ∈ W) (hb : b ≠ 0) : ((1,0) : F × F) ∈ W := by
    have hs := W.sub_mem (upper (a,b) hab) hab
    have he : (c*b,0) ∈ W := by simpa using hs
    have t := W.smul_mem (c*b)⁻¹ he
    change ((c*b)⁻¹*(c*b), (c*b)⁻¹*0) ∈ W at t
    rwa [inv_mul_cancel₀ (mul_ne_zero hc hb),mul_zero] at t
  have rightward (a b : F) (hab : (a,b) ∈ W) (ha : a ≠ 0) :
      ((0,1) : F × F) ∈ W := by
    have hs := W.sub_mem (lower (a,b) hab) hab
    have he : (0,c*a) ∈ W := by simpa using hs
    have t := W.smul_mem (c*a)⁻¹ he
    change ((c*a)⁻¹*0, (c*a)⁻¹*(c*a)) ∈ W at t
    rwa [inv_mul_cancel₀ (mul_ne_zero hc ha),mul_zero] at t
  have e : ((1,0) : F × F) ∈ W := by
    by_cases hy : y = 0
    · have hx : x ≠ 0 := by intro hx; exact hn (by simp [hx,hy])
      exact left 0 1 (rightward _ _ hv hx) one_ne_zero
    exact left _ _ hv hy
  have f := rightward 1 0 e one_ne_zero
  apply top_unique
  rintro ⟨a,b⟩ _
  simpa using W.add_mem (W.smul_mem a e) (W.smul_mem b f)

theorem derivedCongruence {G : Type*} [Group G] (B D : ℕ → Subgroup G)
    (e n : ℕ) (hn : 0 < n) (start : B n ≤ D 0)
    (lombardo : ∀ k, 0 < k → B (2*k + 2*e) ≤ ⁅B k,B k⁆)
    (derived : ∀ j, ⁅D j,D j⁆ ≤ D (j+1)) :
    ∀ j, ∃ k : ℕ, 0 < k ∧ B k ≤ D j := by
  intro j
  induction j with
  | zero => exact ⟨n,hn,start⟩
  | succ j ih =>
    obtain ⟨k,hk,h⟩ := ih
    exact ⟨2*k+2*e,by omega,(lombardo k hk).trans
      ((Subgroup.commutator_mono h h).trans (derived j))⟩

end Q473Plus.Elliptic
