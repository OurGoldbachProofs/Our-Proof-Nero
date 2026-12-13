import Erdos949Regular
/-!
Finite closure version of the regular-case argument. Adapted from Dominik-O22,
erdos949-regular, commit 5af72c59bdfd7ffc9d4456bb90699fb93e0ef9c6,
Apache License 2.0. The closure is specified via eight scalars and three tests.
No external cardinal comparisons or external maximal sets are required.
-/
open Set Erdos949Regular
namespace E949.CHRatio
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def scale (q : ℚ) : Prop := q = 2 ∨ q = 3 ∨ q = 5
def ratio (r : ℚ) : Prop :=
  r = 1 / 32 ∨ scale r ∨ r = 1/4 ∨ r = 1/2 ∨ r = 3/4 ∨ r = 5/4

def test (S : Set V) (q : ℚ) : Set V :=
  (fun f : V => q • f) '' {f | f ∈ S ∧ q • f ∉ S ∧ (2*q) • f ∉ S}

def Blocks (S : Set V) (W : Submodule ℚ V) (C : Set V) : Prop :=
  ∀ x ∈ C, x ∉ W → ∃ y ∈ C, y ∈ W ∧ x+y ∈ S

variable (S : Set V) (hS : SumFree S) (W : Submodule ℚ V)

include hS in
theorem covers (hs : ∃ s ∈ S, s ∈ W)
    (hc : Blocks S W {a | a ∉ S ∧ a+a ∉ S}) :
    ∀ J : ℕ, ∀ e ∉ W, ∃ u ∈ W, (2 ^ J : ℚ) • (e + u) ∈ S := by
  obtain ⟨s₀, hs₀, hs₀W⟩ := hs
  intro J e he
  by_contra hu
  push Not at hu
  have h2 : (2 ^ J : ℚ) ≠ 0 := by positivity
  -- a point whose double is not in `S`
  obtain ⟨u, huW, hu2⟩ : ∃ u ∈ W, (2 ^ J : ℚ) • (e + u) + (2 ^ J : ℚ) • (e + u) ∉ S := by
    by_contra hall
    push Not at hall
    have a1 := hall 0 W.zero_mem
    have a2 := hall ((2 ^ J * 2 : ℚ)⁻¹ • s₀) (W.smul_mem _ hs₀W)
    refine hS _ a1 _ hs₀ ?_
    have h3 : (2 ^ J : ℚ) • ((2 ^ J * 2 : ℚ)⁻¹ • s₀) = (1 / 2 : ℚ) • s₀ := by
      rw [smul_smul]; congr 1; field_simp
    rw [smul_add (2 ^ J : ℚ) e ((2 ^ J * 2 : ℚ)⁻¹ • s₀), h3] at a2
    rw [smul_add (2 ^ J : ℚ) e 0, smul_zero, add_zero]
    convert a2 using 1
    generalize (2 ^ J : ℚ) • e = w
    module
  have hx : (2 ^ J : ℚ) • (e + u) ∉ W := by
    intro hxW
    apply he
    have : e = (2 ^ J : ℚ)⁻¹ • ((2 ^ J : ℚ) • (e + u)) - u := by
      rw [smul_smul, inv_mul_cancel₀ h2, one_smul]; abel
    rw [this]
    exact W.sub_mem (W.smul_mem _ hxW) huW
  obtain ⟨y, -, hyW, hsum⟩ := hc _ ⟨hu u huW,hu2⟩ hx
  refine hu (u + (2 ^ J : ℚ)⁻¹ • y) (W.add_mem huW (W.smul_mem _ hyW)) ?_
  convert hsum using 1
  rw [← add_assoc, smul_add (2 ^ J : ℚ) (e + u), smul_smul, mul_inv_cancel₀ h2, one_smul]

theorem brl_of_diff (r : ℚ)
    (block : ∀ l ∈ W, Blocks S W (Brl S r l))
    (diff : ∀ e ∉ W, ∀ x ∈ Xq S W e 1, ∀ y ∈ Xq S W e 1, r • (x-y) ∉ S) :
    ∀ l ∈ W, Brl S r l ⊆ W := by
  intro l hl a ha
  by_contra haW
  obtain ⟨y,hy,hyW,hadd⟩ := block l hl a ha haW
  have hbW : a + l ∉ W := fun h => haW (by simpa using W.sub_mem h hl)
  have h0 : (0 : V) ∈ Xq S W (a + l) 1 := ⟨W.zero_mem, by simpa using ha.2.2.1⟩
  have h1 : y - l ∈ Xq S W (a + l) 1 := ⟨W.sub_mem hyW hl, by convert hadd using 1; module⟩
  apply diff _ hbW _ h1 _ h0
  simpa using hy.2.2.2

include hS in
lemma bounded_mult (hE : ∀ z ∈ W, Ez S z ⊆ W)
    (hB : ∀ l ∈ W, Brl S (1/32) l ⊆ W)
    (hN : ∀ J : ℕ, ∀ e ∉ W, ∃ u ∈ W, (2 ^ J : ℚ) • (e + u) ∈ S) (e : V) (he : e ∉ W) (z₁ z₂ : V)
    (h1 : z₁ ∈ Xq S W e 1) (h2 : z₂ ∈ Xq S W e 1) (n k : ℕ) (hk : k ≤ 8) : ((k : ℚ) / 2 ^ n) • (z₁ - z₂) ∉ S := by
  let J : ℕ := 5
  have hJ : 4 * k ≤ 2 ^ J := by unfold J; omega
  obtain ⟨u, huW, hu⟩ := hN J e he
  have hu' : u ∈ Xq S W e (2 ^ J) := ⟨huW, hu⟩
  have hQ : (2 ^ J : ℚ) ≠ 0 := by positivity
  have hr : ∀ z ∈ Xq S W e 1, (1 / 2 : ℚ) • (u + z) ∈ Xq S W e (2 ^ J) ∪ Xq S W e (2 ^ (J + 1)) := by
    intro z hz
    have := rule S W e he (2 ^ J) 1 hQ (by rw [show (2 : ℚ) ^ J = 32 by norm_num [J]]; exact hB) u z hu' hz
    rwa [show (2 : ℚ) ^ (J + 1) = 2 * 2 ^ J by norm_num [J]]
  have hm := Xq_mid S W hE e he 1 one_ne_zero z₂ h2 z₁ h1
  obtain ⟨a, b, hab, hd⟩ := pigeon (Xq S W e (2 ^ J)) (Xq S W e (2 ^ (J + 1))) ((1 / 2 : ℚ) • (u + z₂))
    ((1 / 4 : ℚ) • (z₁ - z₂)) (hr _ h2) (by convert hr _ hm using 1; module) (by convert hr _ h1 using 1; module)
  have fin : ∀ J' : ℕ, J ≤ J' → a ∈ Xq S W e (2 ^ J') → b ∈ Xq S W e (2 ^ J') → ((k : ℚ) / 2 ^ n) • (z₁ - z₂) ∉ S := by
    intro J' hJ' ha hb
    have hQ' : (2 ^ J' : ℚ) ≠ 0 := by positivity
    have hle : 4 * k ≤ 2 ^ (n + J') := hJ.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    rcases hd with hd | hd
    · have := diff_not_mem S hS W hE e he (2 ^ J') hQ' a b ha hb (n + J') (4 * k) hle
      rw [hd, smul_smul, smul_smul] at this
      convert this using 2
      push_cast; rw [pow_add]; field_simp
    · have := diff_not_mem S hS W hE e he (2 ^ J') hQ' a b ha hb (n + J') (2 * k) (by omega)
      rw [hd, ← add_smul, smul_smul, smul_smul] at this
      convert this using 2
      push_cast; rw [pow_add]; field_simp; norm_num
      congr 1; ring
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact fin J le_rfl ha hb
  · exact fin (J + 1) (Nat.le_succ J) ha hb

include hS in
lemma brl_all (hE : ∀ z ∈ W, Ez S z ⊆ W)
    (block : ∀ r, ratio r → ∀ l ∈ W, Blocks S W (Brl S r l))
    (hN : ∀ J : ℕ, ∀ e ∉ W, ∃ u ∈ W, (2 ^ J : ℚ) • (e + u) ∈ S) :
    ∀ r, ratio r → ∀ l ∈ W, Brl S r l ⊆ W := by
  have base : ∀ l ∈ W, Brl S (1/32) l ⊆ W := by
    apply brl_of_diff S W _ (block _ (Or.inl rfl))
    intro e he x hx y hy
    have h := diff_not_mem S hS W hE e he 1 one_ne_zero x y hx hy 5 1 (by norm_num)
    norm_num at h
    exact h
  intro r hr
  apply brl_of_diff S W r (block r hr)
  obtain ⟨n,k,hk,rfl⟩ : ∃ n k : ℕ, k ≤ 8 ∧ r = (k : ℚ) / 2 ^ n := by
    rcases hr with rfl | (rfl|rfl|rfl) | rfl | rfl | rfl | rfl
    · exact ⟨5,1,by decide,by norm_num⟩
    · exact ⟨0,2,by decide,by norm_num⟩
    · exact ⟨0,3,by decide,by norm_num⟩
    · exact ⟨0,5,by decide,by norm_num⟩
    · exact ⟨2,1,by decide,by norm_num⟩
    · exact ⟨1,1,by decide,by norm_num⟩
    · exact ⟨2,3,by decide,by norm_num⟩
    · exact ⟨2,5,by decide,by norm_num⟩
  intro e he x hx y hy
  exact bounded_mult S hS W hE base hN e he x y hx hy n k hk

include hS in
lemma bounded_cross (hE : ∀ z ∈ W, Ez S z ⊆ W) (hB : ∀ r, ratio r → ∀ l ∈ W, Brl S r l ⊆ W)
    (hN : ∀ J : ℕ, ∀ e ∉ W, ∃ u ∈ W, (2 ^ J : ℚ) • (e + u) ∈ S) (f f' : V) (hf : f ∈ S) (hfW : f ∉ W) (hf' : f' ∈ S)
    (hfW' : f' ∈ W) (q : ℚ) (scaleq : scale q) : q • (f + f') ∉ S := by
  intro hc
  have h0 : (0 : V) ∈ Xq S W f 1 := ⟨W.zero_mem, by simpa using hf⟩
  have hq : f' ∈ Xq S W f q := ⟨hfW', hc⟩
  have hhalf := rule S W f hfW 1 q one_ne_zero (by simpa using hB q (Or.inr (Or.inl scaleq))) 0 f' h0 hq
  rw [zero_add, mul_one] at hhalf
  obtain ⟨u, huW, hu⟩ := hN 2 f hfW
  have hu' : u ∈ Xq S W f 4 := ⟨huW, by convert hu using 2; norm_num⟩
  have hr : ∀ q' : ℚ, ratio (q'/4) → ∀ z ∈ Xq S W f q', (1 / 2 : ℚ) • (u + z) ∈ Xq S W f 4 ∪ Xq S W f 8 := by
    intro q' hratio z hz
    have := rule S W f hfW 4 q' (by norm_num) (hB _ hratio) u z hu' hz
    convert this using 3; norm_num
  have m0 := hr 1 (by norm_num [ratio,scale]) 0 (by simpa using h0)
  have m1 : (1 / 2 : ℚ) • (u + (1 / 2 : ℚ) • f') ∈ Xq S W f 4 ∪ Xq S W f 8 := by
    rcases hhalf with h | h
    · exact hr 1 (by norm_num [ratio,scale]) _ (by simpa using h)
    · exact hr 2 (by norm_num [ratio,scale]) _ (by simpa using h)
  have m2 := hr q (by rcases scaleq with rfl|rfl|rfl <;> norm_num [ratio,scale]) f' hq
  obtain ⟨a, b, hab, hd⟩ := pigeon (Xq S W f 4) (Xq S W f 8) ((1 / 2 : ℚ) • (u + 0)) ((1 / 4 : ℚ) • f') m0
    (by convert m1 using 1; module) (by convert m2 using 1; module)
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hd with hd | hd
  · have := diff_not_mem S hS W hE f hfW 4 (by norm_num) a b ha hb 0 1 (by norm_num)
    rw [hd] at this
    apply this; convert hf' using 1; module
  · have := diff_not_mem S hS W hE f hfW 4 (by norm_num) a b ha hb 1 1 (by norm_num)
    rw [hd] at this
    apply this; convert hf' using 1; module
  · have := diff_not_mem S hS W hE f hfW 8 (by norm_num) a b ha hb 1 1 (by norm_num)
    rw [hd] at this
    apply this; convert hf' using 1; module
  · have := diff_not_mem S hS W hE f hfW 8 (by norm_num) a b ha hb 2 1 (by norm_num)
    rw [hd] at this
    apply this; convert hf' using 1; module

include hS in
theorem impossible (proper : W ≠ ⊤)
    (meet : S.Nonempty → ∃ s ∈ S, s ∈ W)
    (hE : ∀ z ∈ W, Ez S z ⊆ W)
    (hc : Blocks S W {a | a ∉ S ∧ a+a ∉ S})
    (hb : ∀ r, ratio r → ∀ l ∈ W, Blocks S W (Brl S r l))
    (ht : ∀ q, scale q → Blocks S W (test S q)) : False := by
  obtain ⟨e,he⟩ : ∃ e : V, e ∉ W := by
    by_contra! h
    exact proper (top_unique (fun x _ => h x))
  obtain ⟨f,hf,hfW⟩ : ∃ f ∈ S, f ∉ W := by
    by_cases h : e ∈ S
    · exact ⟨e,h,he⟩
    by_cases h' : e + e ∈ S
    · refine ⟨e+e,h',fun hd => he ?_⟩
      convert W.smul_mem (1/2 : ℚ) hd using 1
      module
    obtain ⟨y,_,hy,hadd⟩ := hc e ⟨h,h'⟩ he
    exact ⟨e+y,hadd,fun hmem => he (by simpa using W.sub_mem hmem hy)⟩
  have hN := covers S hS W (meet ⟨f,hf⟩) hc
  have hB := brl_all S hS W hE hb hN
  have dich : ∀ q, scale q → q • f ∈ S ∨ (2*q) • f ∈ S := by
    intro q hq
    by_contra! han
    have hq0 : q ≠ 0 := by rcases hq with rfl|rfl|rfl <;> norm_num
    have back : ∀ v : V, q • v ∈ W → v ∈ W := by
      intro v hv
      have := W.smul_mem q⁻¹ hv
      rwa [smul_smul, inv_mul_cancel₀ hq0, one_smul] at this
    have hmem : q • f ∈ test S q := ⟨f,⟨hf,han.1,han.2⟩,rfl⟩
    obtain ⟨_,⟨f',hf',rfl⟩,hyW,hadd⟩ :=
      ht q hq _ hmem (fun h => hfW (back f h))
    exact bounded_cross S hS W hE hB hN f f' hf hfW hf'.1 (back f' hyW) q hq
      (by simpa [smul_add] using hadd)
  have h2 := dich 2 (Or.inl rfl)
  have h3 := dich 3 (Or.inr (Or.inl rfl))
  have h5 := dich 5 (Or.inr (Or.inr rfl))
  have add : ∀ a b : ℚ, a • f ∈ S → b • f ∈ S → (a + b) • f ∉ S := fun a b ha hb => by
    rw [add_smul]; exact hS _ ha _ hb
  have f1 : (1 : ℚ) • f ∈ S := by simpa using hf
  have n2 : (2 : ℚ) • f ∉ S := by have := add 1 1 f1 f1; norm_num at this; exact this
  have f4 : (4 : ℚ) • f ∈ S := by
    rcases h2 with h | h
    · exact absurd h n2
    · norm_num at h; exact h
  have n3 : (3 : ℚ) • f ∉ S := fun h => by have := add 1 3 f1 h; norm_num at this; exact this f4
  have f6 : (6 : ℚ) • f ∈ S := by
    rcases h3 with h | h
    · exact absurd h n3
    · norm_num at h; exact h
  have n5 : (5 : ℚ) • f ∉ S := by have := add 1 4 f1 f4; norm_num at this; exact this
  have f10 : (10 : ℚ) • f ∈ S := by
    rcases h5 with h | h
    · exact absurd h n5
    · norm_num at h; exact h
  have := add 4 6 f4 f6
  norm_num at this
  exact this f10

#print axioms impossible
end E949.CHRatio


