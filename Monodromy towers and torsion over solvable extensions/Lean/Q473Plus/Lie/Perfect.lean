import Q473Plus.Lie.Growth
namespace Q473Plus.Lie
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (b : V →ₗ[K] V →ₗ[K] V)

theorem layers_descend (n : ℕ) : layer b ⊤ (n+1) ≤ layer b ⊤ n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    rw [layer]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    rw [layer]
    exact Submodule.subset_span ⟨x,ih hx,y,ih hy,rfl⟩

theorem layer_stable {j : ℕ} (h : layer b ⊤ (j+1) = layer b ⊤ j) (n : ℕ) :
    layer b ⊤ (j+n) = layer b ⊤ j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, layer, ih]
    exact h

theorem layer_eventually [FiniteDimensional K V] {N : ℕ}
    (hN : Module.finrank K V ≤ N) (n : ℕ) :
    layer b ⊤ N ≤ layer b ⊤ n := by
  have anti := antitone_nat_of_succ_le (layers_descend b)
  by_cases hn : n ≤ N
  · exact anti hn
  by_cases ex : ∃ j ≤ N, layer b ⊤ (j+1) = layer b ⊤ j
  · obtain ⟨j,hj,h⟩ := ex
    have h₁ := layer_stable b h (N-j)
    have h₂ := layer_stable b h (n-j)
    rw [Nat.add_sub_of_le hj] at h₁
    rw [Nat.add_sub_of_le (by omega : j ≤ n)] at h₂
    exact (h₁.trans h₂.symm).le
  push Not at ex
  have aux (i : ℕ) (hi : i ≤ N+1) :
      Module.finrank K (layer b ⊤ i) + i ≤ N := by
    induction i with
    | zero =>
      rw [layer, finrank_top, Nat.add_zero]
      exact hN
    | succ i ih =>
      have hlt : Module.finrank K (layer b ⊤ (i+1)) < Module.finrank K (layer b ⊤ i) := by
        by_contra! hh
        exact ex i (by omega) (Submodule.eq_of_le_of_finrank_le (layers_descend b i) hh)
      have := ih (by omega)
      omega
  have := aux (N+1) le_rfl
  omega

def triples : Set V := {z | ∃ e f H : V, b e f = H ∧ b H e = (2 : K) • e ∧
    b f H = (2 : K) • f ∧ (z = e ∨ z = f ∨ z = H)}

theorem triples_perfect [CharZero K] (n : ℕ) :
    Submodule.span K (triples b) ≤ layer b ⊤ n := by
  apply Submodule.span_le.mpr
  rintro z ⟨e,f,H,ef,He,fH,hz⟩
  have h := triple_mem (b := b) (L := ⊤) (p := (1 : K)) (s := 0)
    (d := (2 : K)⁻¹) (by simp) (show e ∈ (⊤ : Submodule K V) by trivial)
    (show f ∈ (⊤ : Submodule K V) by trivial) (show H ∈ (⊤ : Submodule K V) by trivial)
    (by simpa using ef) (by simpa using He) (by simpa using fH) n
  simp only [one_pow, one_smul] at h
  rcases hz with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

end Q473Plus.Lie
