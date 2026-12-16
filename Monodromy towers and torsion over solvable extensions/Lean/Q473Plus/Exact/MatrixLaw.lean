import Q473Plus.Exact.DiagonalMinimum

namespace Q473Plus.Exact
open Matrix Filter
variable {p : ℕ} [Fact p.Prime] {ι κ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem matrixPhaseLaw (A B U V : Matrix ι ι ℚ_[p]) (ua : U*A = 1) (bv : B*V = 1)
    (C : ℝ) (hC : 0 ≤ C)
    (left : ∀ i j, ‖A i j‖ ≤ C) (right : ∀ i j, ‖B i j‖ ≤ C)
    (invLeft : ∀ i j, ‖U i j‖ ≤ C) (invRight : ∀ i j, ‖V i j‖ ≤ C)
    (e : ℕ → ι → ℤ) (r b : ι → ℚ) (P : ℕ → Prop)
    (often : ∀ N : ℕ, ∃ n ≥ N, P n)
    (law : ∀ n, P n → ∀ i, (e n i : ℚ) = r i * 2^n + b i)
    (f : κ ↪ ι) (best : ∀ g : κ ↪ ι, (∑ i, r (f i)) ≤ ∑ i, r (g i)) :
    ∃ c : ℚ, ∀ᶠ n in atTop, P n →
      minorMinimum κ (A * diagonal (fun i => (p : ℚ_[p]) ^ e n i) * B)
        ((∑ i, r (f i)) * 2^n + c) := by
  classical
  let R := fun g : κ ↪ ι => ∑ i, r (g i)
  let T := fun g : κ ↪ ι => ∑ i, b (g i)
  obtain ⟨g,_,hmin,he⟩ := leastExponent Finset.univ
    (show (Finset.univ : Finset (κ ↪ ι)).Nonempty from ⟨f,Finset.mem_univ _⟩) R T
  have rs : R g = R f := le_antisymm (hmin f (Finset.mem_univ _)) (best g)
  have occur : ∃ (row col : κ → ι) (n : ℕ), P n ∧ scaledMinor A B row col e n ≠ 0 := by
    obtain ⟨N,_,hN⟩ := often 0
    by_contra h
    have zero (u v : κ → ι) : scaledMinor A B u v e N = 0 :=
      Classical.byContradiction fun ne => h ⟨u,v,N,hN,ne⟩
    have hle := transformedLower A B U V (fun i => (p : ℚ_[p]) ^ e N i) f
      f.injective ua bv C 0 hC le_rfl invLeft invRight
      (fun u v _ _ => by change ‖scaledMinor A B u v e N‖ ≤ 0; rw [zero,norm_zero])
    rw [mul_zero,mul_zero] at hle
    have pn : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    exact (norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr
      (fun i _ => zpow_ne_zero (e N (f i)) pn))).not_ge hle
  obtain ⟨s,c,hm⟩ := phaseMinorMinimum A B e r b P law occur
  obtain ⟨m,hcomp⟩ := twoSideComparison κ A B U V ua bv C hC left right invLeft invRight
  have bounded : ∀ᶠ n in atTop, P n →
      |s*2^n+c - (R g*2^n+T g)| ≤ (m : ℚ) := by
    filter_upwards [he,hm] with n hn hv hp
    have sum (u : κ ↪ ι) : (∑ i, (e n (u i) : ℚ)) = R u*2^n + T u := by
      simp only [R,T,law n hp,Finset.sum_add_distrib,Finset.sum_mul]
    have least (u : κ ↪ ι) : (∑ i, e n (g i)) ≤ ∑ i, e n (u i) := by
      have h := hn u (Finset.mem_univ _)
      rw [← sum g,← sum u,← Int.cast_sum,← Int.cast_sum] at h
      exact_mod_cast h
    rw [← sum g]
    exact hcomp _ _ _ (diagonalMinimum (p := p) (e n) g least) (hv hp)
  have same : s = R g := by
    rcases lt_trichotomy s (R g) with h | h | h
    · obtain ⟨N,hN⟩ := eventually_atTop.mp
        (bounded.and (compareExponents h (c+m) (T g)))
      obtain ⟨n,hn,hp⟩ := often N
      linarith [(abs_le.mp ((hN n hn).1 hp)).1,(hN n hn).2]
    · exact h
    · obtain ⟨N,hN⟩ := eventually_atTop.mp
        (bounded.and (compareExponents h (T g+m) c))
      obtain ⟨n,hn,hp⟩ := often N
      linarith [(abs_le.mp ((hN n hn).1 hp)).2,(hN n hn).2]
  rw [same,rs] at hm
  exact ⟨c,hm⟩

end Q473Plus.Exact
