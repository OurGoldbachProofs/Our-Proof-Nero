import Q484.Local.GridFiniteRows
import Q484.Local.CoefficientHeight

namespace Q484.Local
open NumberField MvPolynomial Q484.Arch Q484.Tensor

theorem waveJet {F I V : Type} [Field F] [NumberField F] [DecidableEq I]
    {d J m₀ s₀ : ℕ} (y : ℝ) (S : Finset (Fin d → ℕ))
    (hj : ∀ k ∈ S, (∑ j, k j) ≤ J)
    (jet : (Fin (m₀*s₀) × Bool) → ℤ → I → (Fin d → ℕ) → MvPolynomial V F)
    (Hrow : ℝ) (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (good : FinitePlace F → I → Prop) (good' : InfinitePlace F → I → Prop)
    (degree : ℕ)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u : waveDomain m₀ s₀ y,
      ∃ k : Fin d → ℕ, (∑ j, k j) ≤ J ∧ ∃ e, (jet u.1.1 u.1.2 i k).coeff e = z) Hrow)
    (hf : ∀ (l : FinitePlace F) (u : waveDomain m₀ s₀ y) i, good l i →
      ∀ k : Fin d → ℕ, (∑ j, k j) ≤ J → ∀ e,
      l ((jet u.1.1 u.1.2 i k).coeff e) ≤ (2 : ℝ) ^ b l)
    (ha : ∀ (l : InfinitePlace F) (u : waveDomain m₀ s₀ y) i, good' l i →
      ∀ k : Fin d → ℕ, (∑ j, k j) ≤ J → ∀ e,
      ‖l.embedding ((jet u.1.1 u.1.2 i k).coeff e)‖ ≤ (2 : ℝ) ^ aa l)
    (hd : ∀ (u : waveDomain m₀ s₀ y) i (k : Fin d → ℕ), (∑ j, k j) ≤ J →
      (jet u.1.1 u.1.2 i k).totalDegree ≤ degree) :
    let raw := fun q z => polyGridJet S (jet q z)
    (∀ i, jointEnvelope (K := F) (fun z => ∃ u : waveDomain m₀ s₀ y, ∃ k r e,
      (raw u.1.1 u.1.2 (i,k) (i,r)).coeff e = z) Hrow) ∧
    (∀ q z (i j : I × ↥S), i.1 ≠ j.1 → raw q z i j = 0) ∧
    (∀ (l : FinitePlace F) (u : waveDomain m₀ s₀ y) e i, good l i → ∀ k r,
      l ((raw u.1.1 u.1.2 (i,k) (i,r)).coeff e) ≤ (2 : ℝ) ^ b l) ∧
    (∀ (l : InfinitePlace F) (u : waveDomain m₀ s₀ y) e i, good' l i → ∀ k r,
      ‖l.embedding ((raw u.1.1 u.1.2 (i,k) (i,r)).coeff e)‖ ≤ (2 : ℝ) ^ aa l) ∧
    (∀ (u : waveDomain m₀ s₀ y) i j, (raw u.1.1 u.1.2 i j).totalDegree ≤ degree) := by
  intro raw
  have finite (l : FinitePlace F) (u : waveDomain m₀ s₀ y) (i : I) {B : ℝ} (hB : 0 ≤ B)
      (h : ∀ k : Fin d → ℕ, (∑ j, k j) ≤ J → ∀ e, l ((jet u.1.1 u.1.2 i k).coeff e) ≤ B)
      (e : V →₀ ℕ) (k r : ↥S) : l ((raw u.1.1 u.1.2 (i,k) (i,r)).coeff e) ≤ B := by
    simpa only [raw, polyGridJet, Matrix.of_apply, ite_true] using
      polyGridFiniteBound S hj (fun _ : Fin 1 => jet u.1.1 u.1.2 i) l 0 hB h e k r
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨f,a,hf0,ha0,hf1,ha1,hcost⟩ := hrow i
    refine ⟨f,a,hf0,ha0,?_,?_,hcost⟩
    · rintro l _ ⟨u,k,r,e,rfl⟩
      exact finite l u i (Real.exp_pos _).le
        (fun m hm d' => hf1 l _ ⟨u,m,hm,d',rfl⟩) e k r
    · rintro l _ ⟨u,k,r,e,rfl⟩
      exact polyGridJet_bound S hj (jet u.1.1 u.1.2) l.embedding i (Real.exp_pos _).le
        (fun m hm d' => ha1 l _ ⟨u,m,hm,d',rfl⟩) e k r
  · intro q z i j h
    simp [raw, polyGridJet, h]
  · intro l u e i hi k r
    exact finite l u i (by positivity) (hf l u i hi) e k r
  · intro l u e i hi k r
    exact polyGridJet_bound S hj (jet u.1.1 u.1.2) l.embedding i (by positivity)
      (ha l u i hi) e k r
  · intro u i j
    simp only [raw, polyGridJet, Matrix.of_apply]
    split_ifs
    · exact hd u _ _ ((Finset.sum_le_sum (fun a _ => Nat.sub_le (i.2.val a) (j.2.val a))).trans
        (hj i.2.val i.2.property))
    all_goals simp

end Q484.Local
